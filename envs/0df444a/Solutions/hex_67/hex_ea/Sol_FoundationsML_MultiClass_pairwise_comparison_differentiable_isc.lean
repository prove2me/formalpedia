-- Prove2me | solution 1 for FoundationsML.MultiClass.pairwise_comparison_differentiable_isc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:17.404921+00:00
-- url     : https://prove2.me/submissions/550ed024-9ea6-4d9f-a6f4-2f05a3e73327

import Mathlib

open Finset Filter Topology

namespace ZT6Aux

/-- Extension of an antitone `φ` to the extended reals, with values in `[0,∞]`:
`φ̄(⊥) = sup φ`, `φ̄(x) = φ(x)`, `φ̄(⊤) = inf φ`. -/
noncomputable def ext (φ : ℝ → ℝ) (x : EReal) : ENNReal :=
  (⨅ (y : ℝ) (_ : (y : EReal) ≤ x), ENNReal.ofReal (φ y)) ⊓ ⨆ y : ℝ, ENNReal.ofReal (φ y)

lemma ext_coe {φ : ℝ → ℝ} (hφ : Antitone φ) (x : ℝ) : ext φ x = ENNReal.ofReal (φ x) := by
  have h1 : (⨅ (y : ℝ) (_ : (y : EReal) ≤ x), ENNReal.ofReal (φ y)) = ENNReal.ofReal (φ x) :=
    le_antisymm (iInf₂_le x (le_refl (x : EReal))) (le_iInf₂ fun y hy =>
      ENNReal.ofReal_le_ofReal (hφ (EReal.coe_le_coe_iff.1 hy)))
  rw [ext, h1]
  exact inf_eq_left.2 (le_iSup (fun y => ENNReal.ofReal (φ y)) x)

lemma ext_antitone (φ : ℝ → ℝ) : Antitone (ext φ) := by
  intro a b hab
  refine inf_le_inf_right _ (le_iInf₂ fun y hy => iInf₂_le y (hy.trans hab))

lemma ext_top (φ : ℝ → ℝ) : ext φ ⊤ = ⨅ y : ℝ, ENNReal.ofReal (φ y) := by
  rw [ext]
  simp only [le_top, iInf_pos]
  exact inf_eq_left.2 iInf_le_iSup

lemma ext_bot (φ : ℝ → ℝ) : ext φ ⊥ = ⨆ y : ℝ, ENNReal.ofReal (φ y) := by
  rw [ext]
  have : ∀ y : ℝ, ¬ ((y : EReal) ≤ ⊥) := fun y h => EReal.coe_ne_bot y (le_bot_iff.1 h)
  simp [this]

lemma ext_le_of_lt (φ : ℝ → ℝ) {x : EReal} {y : ℝ} (h : (y : EReal) < x) :
    ext φ x ≤ ENNReal.ofReal (φ y) :=
  inf_le_left.trans (iInf₂_le y h.le)

lemma ext_continuous {φ : ℝ → ℝ} (hφ : Antitone φ) (hc : Continuous φ) :
    Continuous (ext φ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using EReal.rec with
  | bot =>
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [ext_bot] at ha
      obtain ⟨y, hy⟩ := lt_iSup_iff.1 ha
      filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe y)] with z hz
      exact hy.trans_le ((ext_coe hφ y).symm.le.trans (ext_antitone φ (le_of_lt hz)))
    · exact Eventually.of_forall fun z => (ext_antitone φ bot_le).trans_lt ha
  | top =>
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact Eventually.of_forall fun z => ha.trans_le (ext_antitone φ le_top)
    · rw [ext_top] at ha
      obtain ⟨y, hy⟩ := iInf_lt_iff.1 ha
      filter_upwards [Ioi_mem_nhds (EReal.coe_lt_top y)] with z hz
      exact (ext_le_of_lt φ hz).trans_lt hy
  | coe x =>
    have h : ContinuousAt (ext φ ∘ Real.toEReal) x := by
      have : ext φ ∘ Real.toEReal = fun x => ENNReal.ofReal (φ x) := funext fun x => ext_coe hφ x
      rw [this]
      exact (ENNReal.continuous_ofReal.comp hc).continuousAt
    exact (EReal.isOpenEmbedding_coe.continuousAt_iff).1 h

lemma lt_zero_of_pos {φ : ℝ → ℝ} (hφ : Antitone φ) (hd : DifferentiableAt ℝ φ 0)
    (h' : deriv φ 0 < 0) {t : ℝ} (ht : 0 < t) : φ t < φ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt).mono_left
    (nhdsWithin_mono _ (fun z (hz : 0 < z) => ne_of_gt hz))
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s⁻¹ • (φ (0 + s) - φ 0) < 0 := hs (Iio_mem_nhds h')
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht)).exists
  have hspos : 0 < s := hs2.1
  simp only [zero_add, smul_eq_mul] at hs1
  have : φ s - φ 0 < 0 := by
    by_contra hc
    push Not at hc
    exact absurd hs1 (not_lt.2 (mul_nonneg (inv_nonneg.2 hspos.le) hc))
  linarith [hφ hs2.2.le]

end ZT6Aux

open ZT6Aux in
theorem solution {K : ℕ} (φ : ℝ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z) (hφm : Antitone φ)
    (hφd : ∀ z, DifferentiableAt ℝ φ z) (hφ' : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq : ∀ c, 0 ≤ q c) (i j : Fin K) (hij : q i < q j) :
    ∃ η > 0, ∀ f : Fin K → ℝ, f j ≤ f i →
      ∃ g : Fin K → ℝ, ∑ c, q c * ∑ k, φ (g c - g k) + η ≤ ∑ c, q c * ∑ k, φ (f c - f k) := by
  classical
  set W : (Fin K → ℝ) → ℝ := fun g => ∑ c, q c * ∑ k, φ (g c - g k) with hWdef
  have hW0 : ∀ g, 0 ≤ W g := fun g =>
    sum_nonneg fun c _ => mul_nonneg (hq c) (sum_nonneg fun k _ => hφ0 _)
  set Ws := ⨅ g, W g
  have hbdd : BddBelow (Set.range W) := ⟨0, by rintro _ ⟨g, rfl⟩; exact hW0 g⟩
  have hWs_le : ∀ g, Ws ≤ W g := fun g => ciInf_le hbdd g
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  have hqj : 0 < q j := (hq i).trans_lt hij
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun z => (hφd z).continuousAt
  by_contra hcon
  push Not at hcon
  choose f hfij hfW using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity)
  have hfle : ∀ m : ℕ, W (f m) ≤ Ws + 1 / ((m : ℝ) + 1) := by
    intro m
    have : W (f m) - 1 / ((m : ℝ) + 1) ≤ Ws := le_ciInf fun g => by linarith [hfW m g]
    linarith
  have hfconv : Tendsto (fun m => W (f m)) atTop (𝓝 Ws) := by
    have h := tendsto_const_nhds (x := Ws).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun m => hWs_le _) hfle
  -- limiting configuration of differences
  set Dm : ℕ → (Fin K × Fin K → EReal) := fun m p => ((f m p.1 - f m p.2 : ℝ) : EReal)
  obtain ⟨D, ψ, hψ, hD⟩ := CompactSpace.tendsto_subseq Dm
  have hDp : ∀ p, Tendsto (fun m => ((f (ψ m) p.1 - f (ψ m) p.2 : ℝ) : EReal)) atTop (𝓝 (D p)) :=
    fun p => tendsto_pi_nhds.1 hD p
  -- extended risk
  set WB : (Fin K × Fin K → EReal) → ENNReal := fun E => ∑ p, ENNReal.ofReal (q p.1) * ext φ (E p)
    with hWBdef
  have hWBc : Continuous WB := continuous_finsetSum _ fun p _ =>
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      ((ext_continuous hφm hφc).comp (continuous_apply p))
  have hWBcoe : ∀ g : Fin K → ℝ,
      WB (fun p => ((g p.1 - g p.2 : ℝ) : EReal)) = ENNReal.ofReal (W g) := by
    intro g
    simp only [hWBdef, ext_coe hφm, hWdef, Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hq c) (sum_nonneg fun k _ => hφ0 _)]
    refine sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_mul (hq c), ENNReal.ofReal_sum_of_nonneg fun k _ => hφ0 _, mul_sum]
  have hlim : ∀ (g : ℕ → Fin K → ℝ) (E : Fin K × Fin K → EReal),
      (∀ p, Tendsto (fun m => ((g m p.1 - g m p.2 : ℝ) : EReal)) atTop (𝓝 (E p))) →
      ENNReal.ofReal Ws ≤ WB E := by
    intro g E hg
    have h := (hWBc.tendsto E).comp (tendsto_pi_nhds.2 hg)
    refine ge_of_tendsto' h fun m => ?_
    simp only [Function.comp_apply, hWBcoe]
    exact ENNReal.ofReal_le_ofReal (hWs_le _)
  have hWBD : WB D = ENNReal.ofReal Ws := by
    refine tendsto_nhds_unique ((hWBc.tendsto D).comp hD) ?_
    have h := (ENNReal.tendsto_ofReal hfconv).comp hψ.tendsto_atTop
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, Dm, hWBcoe]
  have hfin : WB D ≠ ⊤ := by rw [hWBD]; exact ENNReal.ofReal_ne_top
  have hdiag : ∀ a, D (a, a) = 0 := fun a =>
    tendsto_nhds_unique (hDp (a, a)) (by simp)
  have hDij : 0 ≤ D (i, j) := ge_of_tendsto' (hDp (i, j)) fun m =>
    EReal.coe_nonneg.2 (sub_nonneg.2 (hfij (ψ m)))
  have hWBrow : ∀ E : Fin K × Fin K → EReal,
      WB E = ∑ c, ENNReal.ofReal (q c) * ∑ k, ext φ (E (c, k)) := by
    intro E; simp only [hWBdef, Fintype.sum_prod_type, mul_sum]
  have split2 : ∀ a : Fin K → ENNReal, ∑ c, a c = a i + a j + ∑ c ∈ (univ.erase i).erase j, a c := by
    intro a
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ j⟩),
      add_assoc]
  rcases hDij.lt_or_eq with hpos | hzero
  · -- Case A: strict separation in the limit; swapping i and j strictly lowers the risk
    set σ := Equiv.swap i j
    have hσge : ENNReal.ofReal Ws ≤ WB (fun p => D (σ p.1, σ p.2)) :=
      hlim (fun m => f (ψ m) ∘ σ) _ fun p => by simpa using hDp (σ p.1, σ p.2)
    set r : Fin K → ENNReal := fun c => ∑ k, ext φ (D (c, k))
    have hWBσ : WB (fun p => D (σ p.1, σ p.2)) = ∑ c, ENNReal.ofReal (q (σ c)) * r c := by
      rw [hWBrow]
      have h1 : ∀ c, ∑ k, ext φ (D (σ c, σ k)) = r (σ c) := fun c =>
        Equiv.sum_comp σ (fun k => ext φ (D (σ c, k)))
      simp only [h1]
      rw [← Equiv.sum_comp σ (fun c => ENNReal.ofReal (q (σ c)) * r c)]
      simp [σ, Equiv.swap_apply_self]
    have hWBr : WB D = ∑ c, ENNReal.ofReal (q c) * r c := hWBrow D
    -- comparison of rows i and j
    have hrow_le : ∀ k, ext φ (D (i, k)) ≤ ext φ (D (j, k)) := by
      intro k
      refine ext_antitone φ (le_of_tendsto_of_tendsto' (hDp (j, k)) (hDp (i, k)) fun m => ?_)
      exact EReal.coe_le_coe_iff.2 (by linarith [hfij (ψ m)])
    have hrow_lt : ext φ (D (i, j)) < ext φ (D (j, j)) := by
      rw [hdiag, ← EReal.coe_zero, ext_coe hφm]
      obtain ⟨t, ht0, ht⟩ := EReal.lt_iff_exists_real_btwn.1 hpos
      have ht0' : (0:ℝ) < t := by exact_mod_cast ht0
      have hlt := lt_zero_of_pos hφm (hφd 0) hφ' ht0'
      refine (ext_le_of_lt φ ht).trans_lt ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hφ0 t])).2 hlt
    have hrj_le : ENNReal.ofReal (q j) * r j ≤ WB D := by
      rw [hWBr, split2]
      exact le_add_right (le_add_self)
    have hrj : r j ≠ ⊤ := by
      intro h
      have : ENNReal.ofReal (q j) * r j = ⊤ := by
        rw [h]; exact ENNReal.mul_top (by simpa using hqj)
      exact hfin (top_le_iff.1 (this ▸ hrj_le))
    have hri : r i < r j := by
      have hsi : r i = ext φ (D (i, j)) + ∑ k ∈ univ.erase j, ext φ (D (i, k)) :=
        (add_sum_erase _ _ (mem_univ j)).symm
      have hsj : r j = ext φ (D (j, j)) + ∑ k ∈ univ.erase j, ext φ (D (j, k)) :=
        (add_sum_erase _ _ (mem_univ j)).symm
      rw [hsi, hsj]
      have hrest_ne : ∑ k ∈ univ.erase j, ext φ (D (j, k)) ≠ ⊤ :=
        ne_top_of_le_ne_top hrj (hsj ▸ le_add_self)
      have hle := sum_le_sum fun k (_ : k ∈ univ.erase j) => hrow_le k
      exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hrest_ne hle) hrow_lt hle
    have hri_ne : r i ≠ ⊤ := ne_top_of_lt hri
    set R := ∑ c ∈ (univ.erase i).erase j, ENNReal.ofReal (q c) * r c
    have hRσ : ∑ c ∈ (univ.erase i).erase j, ENNReal.ofReal (q (σ c)) * r c = R := by
      refine sum_congr rfl fun c hc => ?_
      have hcj := ne_of_mem_erase hc
      have hci := ne_of_mem_erase (mem_of_mem_erase hc)
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj]
    have hR : R ≠ ⊤ := ne_top_of_le_ne_top hfin (by rw [hWBr, split2]; exact le_add_self)
    have key : ENNReal.ofReal (q j) * r i + ENNReal.ofReal (q i) * r j <
        ENNReal.ofReal (q i) * r i + ENNReal.ofReal (q j) * r j := by
      rw [← ENNReal.ofReal_toReal hri_ne, ← ENNReal.ofReal_toReal hrj]
      have ha := ENNReal.toReal_nonneg (a := r i)
      have hb := ENNReal.toReal_nonneg (a := r j)
      have hab : (r i).toReal < (r j).toReal := (ENNReal.toReal_lt_toReal hri_ne hrj).2 hri
      rw [← ENNReal.ofReal_mul (hq j), ← ENNReal.ofReal_mul (hq i), ← ENNReal.ofReal_mul (hq i),
        ← ENNReal.ofReal_mul (hq j), ← ENNReal.ofReal_add (mul_nonneg (hq j) ha) (mul_nonneg (hq i) hb),
        ← ENNReal.ofReal_add (mul_nonneg (hq i) ha) (mul_nonneg (hq j) hb)]
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (add_nonneg (mul_nonneg (hq j) ha) (mul_nonneg (hq i) hb))).2 ?_
      nlinarith
    have hlt : WB (fun p => D (σ p.1, σ p.2)) < WB D := by
      rw [hWBσ, hWBr, split2, split2 (fun c => ENNReal.ofReal (q c) * r c), hRσ]
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ENNReal.add_lt_add_right hR key
    exact absurd (hWBD ▸ hσge) (not_le.2 hlt)
  · -- Case B: D (i,j) = 0; first-order conditions at the limit configuration
    have hadd : ∀ a b c, (D (a, b) = 0 ∨ D (b, c) = 0) → D (a, c) = D (a, b) + D (b, c) := by
      intro a b c h
      have hca : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (D (a, b), D (b, c)) := by
        rcases h with h | h
        · exact EReal.continuousAt_add (Or.inl (by rw [h]; simp)) (Or.inl (by rw [h]; simp))
        · exact EReal.continuousAt_add (Or.inr (by rw [h]; simp)) (Or.inr (by rw [h]; simp))
      have h2 := hca.tendsto.comp ((hDp (a, b)).prodMk_nhds (hDp (b, c)))
      refine tendsto_nhds_unique (hDp (a, c)) (h2.congr fun m => ?_)
      simp only [Function.comp_apply, ← EReal.coe_add]
      congr 1; ring
    have hij0 : D (i, j) = 0 := hzero.symm
    have hji0 : D (j, i) = 0 := by
      have := hadd i j i (Or.inl hij0)
      rw [hdiag, hij0, zero_add] at this
      exact this.symm
    set σ := Equiv.swap i j
    have hrowσ : ∀ a c, D (σ a, c) = D (a, c) := by
      intro a c
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left, hadd j a c (Or.inl hji0), hji0, zero_add]
      by_cases haj : a = j
      · subst haj
        rw [Equiv.swap_apply_right, hadd i a c (Or.inl hij0), hij0, zero_add]
      rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hcolσ : ∀ a c, D (a, σ c) = D (a, c) := by
      intro a c
      by_cases hci : c = i
      · subst hci
        rw [Equiv.swap_apply_left, hadd a j c (Or.inr hji0), hji0, add_zero]
      by_cases hcj : c = j
      · subst hcj
        rw [Equiv.swap_apply_right, hadd a i c (Or.inr hij0), hij0, add_zero]
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj]
    have hinv : ∀ p : Fin K × Fin K, D (σ p.1, σ p.2) = D p := fun p => by
      rw [hrowσ, hcolσ]
    -- first-order condition in coordinate c
    set fin : Fin K × Fin K → Prop := fun p => D p ≠ ⊤ ∧ D p ≠ ⊥
    set x : Fin K × Fin K → ℝ := fun p => (D p).toReal
    set s : Fin K → Fin K × Fin K → ℝ := fun c p =>
      (if p.1 = c then 1 else 0) - (if p.2 = c then 1 else 0)
    have hFOC : ∀ c, ∑ p, (if fin p then q p.1 * (deriv φ (x p) * s c p) else 0) = 0 := by
      intro c
      set G : ℝ → ℝ := fun t => ∑ p, if fin p then q p.1 * φ (x p + t * s c p) else 0
      set C : ENNReal := ∑ p, if fin p then 0 else ENNReal.ofReal (q p.1) * ext φ (D p)
      have hdec : ∀ t : ℝ, WB (fun p => D p + ((t * s c p : ℝ) : EReal)) =
          ENNReal.ofReal (G t) + C := by
        intro t
        have hG0 : ∀ p, 0 ≤ (if fin p then q p.1 * φ (x p + t * s c p) else 0) := fun p => by
          split_ifs
          · exact mul_nonneg (hq _) (hφ0 _)
          · exact le_rfl
        simp only [G, C, hWBdef]
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ => hG0 p, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : fin p
        · rw [if_pos hp, if_pos hp, add_zero, ENNReal.ofReal_mul (hq _)]
          have hDx : D p = ((x p : ℝ) : EReal) := (EReal.coe_toReal hp.1 hp.2).symm
          rw [hDx, ← EReal.coe_add, ext_coe hφm]
        · rw [if_neg hp, if_neg hp, ENNReal.ofReal_zero, zero_add]
          have : D p + ((t * s c p : ℝ) : EReal) = D p := by
            simp only [fin, not_and_or, not_not] at hp
            rcases hp with h | h
            · rw [h]; exact EReal.top_add_coe _
            · rw [h]; exact EReal.bot_add _
          rw [this]
      have hD0 : WB D = ENNReal.ofReal (G 0) + C := by
        rw [← hdec 0]; congr 1; funext p; simp
      have hCne : C ≠ ⊤ := ne_top_of_le_ne_top hfin (hD0 ▸ le_add_self)
      have hGmin : ∀ t, G 0 ≤ G t := by
        intro t
        have hge : ENNReal.ofReal Ws ≤ WB (fun p => D p + ((t * s c p : ℝ) : EReal)) := by
          refine hlim (fun m a => f (ψ m) a + if a = c then t else 0) _ fun p => ?_
          have hca : ContinuousAt (fun z : EReal × EReal => z.1 + z.2)
              (D p, ((t * s c p : ℝ) : EReal)) :=
            EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
          refine (hca.tendsto.comp ((hDp p).prodMk_nhds tendsto_const_nhds)).congr fun m => ?_
          simp only [Function.comp_apply, ← EReal.coe_add, s]
          congr 1
          split_ifs <;> ring
        rw [← hWBD, hD0, hdec t] at hge
        have h1 := (ENNReal.add_le_add_iff_right hCne).1 hge
        have hGt : 0 ≤ G t := sum_nonneg fun p _ => by
          split_ifs
          · exact mul_nonneg (hq _) (hφ0 _)
          · exact le_rfl
        exact (ENNReal.ofReal_le_ofReal_iff hGt).1 h1
      have hderiv : HasDerivAt G
          (∑ p, if fin p then q p.1 * (deriv φ (x p) * s c p) else 0) 0 := by
        refine HasDerivAt.fun_sum fun p _ => ?_
        by_cases hp : fin p
        · simp only [if_pos hp]
          have hin : HasDerivAt (fun t : ℝ => x p + t * s c p) (s c p) 0 := by
            simpa using ((hasDerivAt_id (0:ℝ)).mul_const (s c p)).const_add (x p)
          have hout : HasDerivAt φ (deriv φ (x p)) (x p + 0 * s c p) := by
            rw [zero_mul, add_zero]; exact (hφd _).hasDerivAt
          exact (hout.comp 0 hin).const_mul (q p.1)
        · simp only [if_neg hp]; exact hasDerivAt_const _ _
      exact (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hGmin) hderiv)
    -- combine the conditions in coordinates i and j
    have hFj' : ∑ p, (if fin p then q (σ p.1) * (deriv φ (x p) * s i p) else 0) = 0 := by
      rw [← Equiv.sum_comp (Equiv.prodCongr σ σ)]
      refine (sum_congr rfl fun p _ => ?_).trans (hFOC j)
      simp only [Equiv.prodCongr_apply]
      have hp1 : Prod.map σ σ p = (σ p.1, σ p.2) := rfl
      have h1 : fin (Prod.map σ σ p) ↔ fin p := by rw [hp1]; simp only [fin, hinv]
      have h2 : x (Prod.map σ σ p) = x p := by
        rw [hp1]
        show (D (σ p.1, σ p.2)).toReal = (D p).toReal
        rw [hinv]
      have h3 : s i (Prod.map σ σ p) = s j p := by
        rw [hp1]
        simp only [s, σ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      have h4 : q (σ (Prod.map σ σ p).1) = q p.1 := by rw [hp1]; simp [σ, Equiv.swap_apply_self]
      by_cases hp : fin p
      · rw [if_pos (h1.2 hp), if_pos hp, h2, h3, h4]
      · rw [if_neg (fun h => hp (h1.1 h)), if_neg hp]
    have hdiff : ∑ p, (if fin p then (q p.1 - q (σ p.1)) * deriv φ (x p) * s i p else 0) = 0 := by
      have e : (∑ p, if fin p then (q p.1 - q (σ p.1)) * deriv φ (x p) * s i p else 0) =
          (∑ p, if fin p then q p.1 * (deriv φ (x p) * s i p) else 0) -
            ∑ p, (if fin p then q (σ p.1) * (deriv φ (x p) * s i p) else 0) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_; split_ifs <;> ring
      rw [e, hFOC i, hFj', sub_zero]
    have hdn : ∀ z, deriv φ z ≤ 0 := fun z => hφm.deriv_nonpos
    have hpos : 0 < ∑ p, (if fin p then (q p.1 - q (σ p.1)) * deriv φ (x p) * s i p else 0) := by
      refine sum_pos' (fun p _ => ?_) ⟨(i, j), mem_univ _, ?_⟩
      · split_ifs with hp
        · by_cases h1 : p.1 = i
          · have hs : 0 ≤ s i p := by
              simp only [s, h1, if_true]; split_ifs <;> norm_num
            rw [h1, Equiv.swap_apply_left]
            exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (hdn _)) hs
          by_cases h2 : p.1 = j
          · have hs : s i p ≤ 0 := by
              simp only [s, h2, if_neg hne.symm]; split_ifs <;> norm_num
            rw [h2, Equiv.swap_apply_right]
            exact mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hdn _)) hs
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, sub_self, zero_mul, zero_mul]
        · exact le_rfl
      · have hfij : fin (i, j) := by simp only [fin, hij0]; exact ⟨EReal.zero_ne_top, EReal.zero_ne_bot⟩
        have hx : x (i, j) = 0 := by simp only [x, hij0, EReal.toReal_zero]
        have hs : s i (i, j) = 1 := by simp [s, hne.symm]
        rw [if_pos hfij, hx, hs, Equiv.swap_apply_left, mul_one]
        exact mul_pos_of_neg_of_neg (by linarith) hφ'
    linarith
