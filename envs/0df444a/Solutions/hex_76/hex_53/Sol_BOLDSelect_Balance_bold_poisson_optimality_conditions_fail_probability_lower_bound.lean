-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_optimality_conditions_fail_probability_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:18:43.758605+00:00
-- url     : https://prove2.me/submissions/f83aa1d8-2d83-45f2-8933-bcfd44298d4d

import Theorems.hex_4a.hex_dc.Thm_BOLDSelect_Balance_bold_poisson_never_resamples_zero_mean

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pp_rateE_ne_top (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : rateE Fam x u θ ≠ ⊤ := by
  unfold rateE
  rw [pf_rateI_pos Fam hFam x u θ hu hθ]
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _)]
  exact ENNReal.ofReal_ne_top

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pz_rateE_top (x : Fin M) (u : ℝ) (hu : 0 < u) : rateE Fam x u 0 = ⊤ := by
  unfold rateE
  rw [pf_rateI_top_θ Fam hFam x u 0 le_rfl hu.ne']
  rfl

lemma pz_rateE_zero (x : Fin M) : rateE Fam x 0 0 = 0 := by
  unfold rateE rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (lt_irrefl 0)]
  simp [lintegral_dirac' _ (by fun_prop : Measurable fun ω : ℝ => ENNReal.ofReal (Real.exp (0 * id ω)))]

lemma pz_rateE_pos (x : Fin M) (t : ℝ) (ht : 0 < t) : rateE Fam x 0 t ≠ 0 := by
  unfold rateE
  rw [pf_rateI_zero Fam hFam x t ht]
  intro h
  rw [EReal.toENNReal_eq_zero_iff] at h
  have : t ≤ 0 := by exact_mod_cast h
  linarith

lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring

end family

lemma pp_root_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b y : Fin M) (hb : 0 < θ b) (hy : 0 < θ y) : 0 < root Fam N θ b y := by
  classical
  unfold root
  split_ifs with h
  · have hm : h.choose ∈ uIcc (θ b) (θ y) := h.choose_spec.1
    generalize h.choose = r at hm ⊢
    rcases le_total (θ b) (θ y) with hl | hl
    · rw [uIcc_of_le hl] at hm; linarith [hm.1]
    · rw [uIcc_of_ge hl] at hm; linarith [hm.1]
  · exact hb

lemma bz_root_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b z : Fin M) (hb : 0 < θ b) (hz : θ z = 0) : 0 ≤ root Fam N θ b z := by
  classical
  unfold root
  split_ifs with h
  · have hm' : h.choose ∈ uIcc (θ b) (θ z) := h.choose_spec.1
    generalize h.choose = r at hm' ⊢
    rw [hz, uIcc_of_ge hb.le] at hm'
    exact hm'.1
  · exact hb.le

lemma pp_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma pp_mean_pos {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (y : Fin M)
    (hθ0 : 0 < θ0 y) (hw : ∀ k, 0 ≤ w y k) (hw0 : 0 < w y 0) (n : ℕ) :
    0 < sampleMean θ0 w xs n y := by
  unfold sampleMean
  split_ifs with h
  · exact hθ0
  · have hN : 0 < sampleCount xs n y := Nat.pos_of_ne_zero h
    have hs : w y 0 ≤ ∑ k ∈ Finset.range (sampleCount xs n y), w y k :=
      Finset.single_le_sum (f := fun k => w y k) (fun k _ => hw k) (Finset.mem_range.2 hN)
    exact div_pos (by linarith) (by exact_mod_cast hN)

lemma pp_mean_one {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (z : Fin M)
    (n : ℕ) (h : sampleCount xs n z = 1) : sampleMean θ0 w xs n z = w z 0 := by
  unfold sampleMean; rw [h]; simp

/-- Pathwise freeze for Poisson BOLD: if all observations are nonnegative, every initial mean
is positive, the first observation of `z` is `0` and the first observation of every other
alternative is positive, then `z` is sampled at most once. -/
lemma pp_freeze {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by
  classical
  have hpos : ∀ n y, y ≠ z → 0 < sampleMean θ0 w xs n y := fun n y hyz =>
    pp_mean_pos θ0 w xs y (hθ0 y) (hw y) (hy y hyz) n
  -- a third alternative besides any two
  have hthird : ∀ b : Fin M, ∃ y, y ≠ b ∧ y ≠ z := by
    intro b
    have hc : 0 < ((Finset.univ.erase b).erase z).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase b) (a := z)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin M))) (a := b)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    exact ⟨y, hy.2, hy.1⟩
  intro n
  induction n with
  | zero => simp [sampleCount]
  | succ n ih =>
    rw [pp_sampleCount_succ]
    rcases Nat.lt_or_ge (sampleCount xs n z) 1 with h0 | h1
    · split_ifs <;> omega
    have hN1 : sampleCount xs n z = 1 := le_antisymm ih h1
    have hθz : sampleMean θ0 w xs n z = 0 := by rw [pp_mean_one θ0 w xs z n hN1, hz]
    have hne : xs n ≠ z := by
      have hc := hxs n
      -- `z` is not a current best
      obtain ⟨y0, hy0, -⟩ := hthird z
      have hzarg : z ∉ argmaxSet (sampleMean θ0 w xs n) := by
        intro hm
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have := hm y0
        rw [hθz] at this
        linarith [hpos n y0 hy0]
      by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
        have hbz : z ≠ b := by
          intro h; apply hzarg; rw [hb, h]; exact Finset.mem_singleton_self _
        obtain ⟨y, hyb, hyz⟩ := hthird b
        have hθb := hpos n b (Ne.symm hbz)
        have hθy := hpos n y hyz
        have hfin : gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤ := by
          have hr := pp_root_pos Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y hθb hθy
          unfold gammaRate
          exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam b _ _ hr hθb), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam y _ _ hr hθy)⟩
        exact bold_poisson_never_resamples_zero_mean Fam hFam (sampleCount xs n)
          (sampleMean θ0 w xs n) b z y hb hθb hbz hθz (by omega) hyb hfin (xs n) hc
      · intro hxz
        exact hzarg (hxz ▸ (hc.1 hcard).1)
    rw [if_neg hne]; omega

/-- Per-stage dichotomy on the freeze event: either the balance sum (12) is infinite, or
`Γ_{x*,z}` is `0` or `∞`, so that `Γ_{x*,z} / Γ_{x*,z} = 0`. -/
lemma pp_dichotomy {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) (xstar : Fin M) (hzx : z ≠ xstar) (n : ℕ) :
    balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar = ⊤ ∨
      gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z = 0 := by
  classical
  set N := sampleCount xs n
  set θ := sampleMean θ0 w xs n
  have hθx : 0 < θ xstar := pp_mean_pos θ0 w xs xstar (hθ0 xstar) (hw xstar) (hy xstar hzx.symm) n
  have hle := pp_freeze hM Fam hFam θ0 hθ0 w hw xs hxs z hz hy n
  have hdiv : ∀ g : ℝ≥0∞, (g = 0 ∨ g = ⊤) → g / g = 0 := by
    rintro g (h | h) <;> simp [h]
  rcases Nat.lt_or_ge (N z) 1 with h0 | h1
  · -- `z` never sampled: `Γ_{x*,z} = 0`
    right; apply hdiv; left
    have hN0 : N z = 0 := by omega
    have hθz : θ z = θ0 z := by
      show sampleMean θ0 w xs n z = θ0 z
      unfold sampleMean; rw [if_pos hN0]
    unfold gammaRate
    rw [hN0, Nat.cast_zero, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos (N xstar) with hx0 | hxp
    · rw [hx0, Nat.cast_zero, zero_mul]
    have hroot : root Fam N θ xstar z = θ xstar := by
      unfold root
      split_ifs with h
      · have hm : h.choose ∈ uIcc (θ xstar) (θ z) := h.choose_spec.1
        have hs := h.choose_spec.2
        generalize h.choose = r at hm hs ⊢
        have hr : 0 < r := by
          rw [hθz] at hm
          rcases le_total (θ xstar) (θ0 z) with hl | hl
          · rw [uIcc_of_le hl] at hm; linarith [hm.1]
          · rw [uIcc_of_ge hl] at hm; linarith [hm.1, hθ0 z]
        rw [hN0, Nat.cast_zero, zero_mul, add_zero, pf_rateD Fam hFam xstar r _ hr hθx] at hs
        have hNx : (0 : ℝ) < N xstar := by exact_mod_cast hxp
        have hlog : Real.log (r / θ xstar) = 0 := by
          rcases mul_eq_zero.1 hs with h | h
          · exact absurd h hNx.ne'
          · exact h
        have := Real.eq_one_of_pos_of_log_eq_zero (div_pos hr hθx) hlog
        field_simp at this
        linarith
      · rfl
    rw [hroot]
    have : rateE Fam xstar (θ xstar) (θ xstar) = 0 := by
      unfold rateE
      rw [pf_rateI_pos Fam hFam xstar _ _ hθx hθx, div_self hθx.ne', Real.log_one]
      simp
    rw [this, mul_zero]
  · have hN1 : N z = 1 := le_antisymm hle h1
    have hθz : θ z = 0 := by
      show sampleMean θ0 w xs n z = 0
      rw [pp_mean_one θ0 w xs z n hN1, hz]
    have hr := bz_root_nonneg Fam N θ xstar z hθx hθz
    rcases hr.lt_or_eq with hr | hr
    · right; apply hdiv; right
      unfold gammaRate
      rw [hθz, pz_rateE_top Fam hFam z _ hr, hN1, Nat.cast_one, one_mul]
      exact add_top _
    · left
      have hterm : rateE Fam xstar (root Fam N θ xstar z) (θ xstar) /
          rateE Fam z (root Fam N θ xstar z) (θ z) = ⊤ := by
        rw [← hr, hθz, pz_rateE_zero Fam hFam z]
        exact ENNReal.div_zero (pz_rateE_pos Fam hFam xstar (θ xstar) hθx)
      have hle : rateE Fam xstar (root Fam N θ xstar z) (θ xstar) /
          rateE Fam z (root Fam N θ xstar z) (θ z) ≤ balanceSum Fam N θ xstar := by
        unfold balanceSum
        exact Finset.single_le_sum
          (f := fun x => rateE Fam xstar (root Fam N θ xstar x) (θ xstar) /
            rateE Fam x (root Fam N θ xstar x) (θ x))
          (fun _ _ => bot_le) (Finset.mem_erase.2 ⟨hzx, Finset.mem_univ _⟩)
      rw [hterm, top_le_iff] at hle
      exact hle

end BOLDSelect.Balance

open BOLDSelect.Balance

lemma pe_prob {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W) (z : Fin M) :
    P (⋂ x, (W x 0) ⁻¹' (if x = z then ({0} : Set ℝ) else Ioi 0)) =
      ENNReal.ofReal (Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) := by
  classical
  have hlaw : ∀ x k (S : Set ℝ), MeasurableSet S →
      P ((W x k) ⁻¹' S) = (poissonMeasure (μ x).toNNReal) ((Nat.cast : ℕ → ℝ) ⁻¹' S) := by
    intro x k S hS
    rw [← Measure.map_apply (hW.meas x k) hS, hW.law x k, hFam, if_pos (hμpos x),
      Measure.map_apply measurable_from_nat hS]
  have hnn : ∀ᵐ ω ∂P, ∀ x k, 0 ≤ W x k ω := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ W x k ω} = (W x k) ⁻¹' Iio 0 := by
      ext ω; simp
    rw [hset, hlaw x k _ measurableSet_Iio]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n; simp
    rw [this, measure_empty]
  set S : Fin M → Set ℝ := fun x => if x = z then {0} else Ioi 0 with hSdef
  have hSm : ∀ x, MeasurableSet (S x) := by
    intro x; simp only [hSdef]; split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ioi
  have hind : iIndepFun (fun x : Fin M => W x 0) P :=
    hW.indep.precomp (g := fun x : Fin M => (x, 0)) (fun a b h => (Prod.mk.inj h).1)
  have hprod : P (⋂ x, (W x 0) ⁻¹' S x) = ∏ x, P ((W x 0) ⁻¹' S x) :=
    hind.meas_iInter (fun x => ⟨S x, hSm x, rfl⟩)
  have hzero : ∀ x, (poissonMeasure (μ x).toNNReal) {0} = ENNReal.ofReal (Real.exp (-μ x)) := by
    intro x
    rw [poissonMeasure_singleton, Real.coe_toNNReal _ (hμpos x).le]
    simp
  have hfz : P ((W z 0) ⁻¹' S z) = ENNReal.ofReal (Real.exp (-μ z)) := by
    rw [hlaw z 0 _ (hSm z)]
    simp only [hSdef, if_pos rfl]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by ext n; simp
    rw [this, hzero]
  have hfy : ∀ y, y ≠ z → P ((W y 0) ⁻¹' S y) = ENNReal.ofReal (1 - Real.exp (-μ y)) := by
    intro y hyz
    rw [hlaw y 0 _ (hSm y)]
    simp only [hSdef, if_neg hyz]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Ioi 0 = ({0} : Set ℕ)ᶜ := by
      ext n; simp [Nat.pos_iff_ne_zero]
    rw [this, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hzero,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hEq : P (⋂ x, (W x 0) ⁻¹' S x) =
      ENNReal.ofReal (Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) := by
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z), hfz,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun y _ => by
        have : Real.exp (-μ y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hμpos y])
        linarith)]
    congr 1
    refine Finset.prod_congr rfl fun y hy => hfy y (Finset.ne_of_mem_erase hy)
  exact hEq

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (∑ z ∈ Finset.univ.erase xstar,
        Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) ≤
      P {ω | ¬ (Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1))} := by
  classical
  set E : Fin M → Set Ω := fun z => ⋂ x, (W x 0) ⁻¹' (if x = z then ({0} : Set ℝ) else Ioi 0)
    with hEdef
  have hEm : ∀ z, MeasurableSet (E z) := by
    intro z
    refine MeasurableSet.iInter fun x => (hW.meas x 0) ?_
    split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ioi
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase xstar) : Set (Fin M)) E := by
    intro z _ z' _ hzz'
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    have a1 := Set.mem_iInter.1 h1 z
    have a2 := Set.mem_iInter.1 h2 z
    simp at a1
    simp only [Set.mem_preimage, if_neg hzz', Set.mem_Ioi] at a2
    linarith
  have hnn : ∀ᵐ ω ∂P, ∀ x k, 0 ≤ W x k ω := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ W x k ω} = (W x k) ⁻¹' Iio 0 := by
      ext ω; simp
    rw [hset, ← Measure.map_apply (hW.meas x k) measurableSet_Iio, hW.law x k, hFam,
      if_pos (hμpos x), Measure.map_apply measurable_from_nat measurableSet_Iio]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n; simp
    rw [this, measure_empty]
  have hsum : P (⋃ z ∈ Finset.univ.erase xstar, E z) = ENNReal.ofReal (∑ z ∈ Finset.univ.erase xstar,
      Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) := by
    rw [measure_biUnion_finset hdisj (fun z _ => hEm z),
      ENNReal.ofReal_sum_of_nonneg (fun z _ => by
        apply mul_nonneg (Real.exp_pos _).le
        apply Finset.prod_nonneg
        intro y _
        have : Real.exp (-μ y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hμpos y])
        linarith)]
    exact Finset.sum_congr rfl fun z _ => pe_prob P Fam hFam μ hμpos W hW z
  rw [← hsum]
  refine measure_mono_ae ?_
  filter_upwards [hnn] with ω hω hmem
  obtain ⟨z, hz_mem, hmemz⟩ := Set.mem_iUnion₂.1 hmem
  have hzx : z ≠ xstar := (Finset.mem_erase.1 hz_mem).1
  have hmem' : ∀ x, W x 0 ω ∈ (if x = z then ({0} : Set ℝ) else Ioi 0) := by
    intro x; exact Set.mem_iInter.1 hmemz x
  have hz : W z 0 ω = 0 := by
    have := hmem' z; simpa using this
  have hy : ∀ y, y ≠ z → 0 < W y 0 ω := by
    intro y hyz; have := hmem' y; simpa [hyz] using this
  rintro ⟨hΔ, hG⟩
  have hD := pp_dichotomy hM Fam hFam θ0 hθ0 (fun x k => W x k ω) hω (fun n => X n ω) (hX ω) z hz hy
    xstar hzx
  have e1 := (ENNReal.tendsto_nhds ENNReal.one_ne_top).1 hΔ (1 / 2) (by norm_num)
  have e2 := (ENNReal.tendsto_nhds ENNReal.one_ne_top).1 (hG z z hzx hzx) (1 / 2) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  rcases hD n with h | h
  · rw [h] at hn1
    exact absurd hn1.2 (by simp)
  · rw [h] at hn2
    have : (1 : ℝ≥0∞) - 1 / 2 ≤ 0 := hn2.1
    norm_num at this
