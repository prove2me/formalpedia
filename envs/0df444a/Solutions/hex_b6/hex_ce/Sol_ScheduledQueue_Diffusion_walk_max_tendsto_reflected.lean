-- Prove2me | solution 1 for ScheduledQueue.Diffusion.walk_max_tendsto_reflected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:38:11.602846+00:00
-- url     : https://prove2.me/submissions/d0fd8702-8811-4197-b9ba-cf67536898b3

import Mathlib
import Definitions.hex_22.hex_55.Def_ScheduledQueue_Diffusion_Setting
import Theorems.hex_fc.hex_19.Thm_DurrettProbability_donsker

open MeasureTheory ProbabilityTheory Set Filter Topology NNReal DurrettProbability

namespace SQWM

/-- the functional `w ↦ sup_t (w 1 - w t)` on `C[0,1]`. -/
noncomputable def one : Icc (0 : ℝ) 1 := ⟨1, by simp⟩

noncomputable def Gf (w : PathSpace) : ℝ := ⨆ t, (w one - w t)

lemma bdd (w : PathSpace) : BddAbove (Set.range fun t => w one - w t) :=
  (isCompact_range (by fun_prop : Continuous fun t => w one - w t)).bddAbove

lemma Gf_le_add (f g : PathSpace) : Gf f ≤ Gf g + 2 * dist f g := by
  unfold Gf
  refine ciSup_le fun t => ?_
  have h1 : |f one - g one| ≤ dist f g := by
    have := ContinuousMap.dist_apply_le_dist (f := f) (g := g) one
    rwa [Real.dist_eq] at this
  have h2 : |f t - g t| ≤ dist f g := by
    have := ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
    rwa [Real.dist_eq] at this
  have h3 : g one - g t ≤ ⨆ s, (g one - g s) := le_ciSup (bdd g) t
  have := (abs_le.1 h1).2
  have := (abs_le.1 h2).1
  linarith

lemma continuous_Gf : Continuous Gf := by
  have : LipschitzWith (2 : ℝ≥0) Gf := LipschitzWith.of_le_add_mul 2 fun f g => by
    have := Gf_le_add f g; push_cast; linarith
  exact this.continuous

lemma interp_eq (x : ℕ → ℝ) (a : ℕ) (u : ℝ) (hau : (a : ℝ) ≤ u) (hu : u ≤ a + 1) :
    ∀ n, a < n → ∑ k ∈ Finset.range n, x k * max 0 (min 1 (u - k)) =
      (∑ k ∈ Finset.range a, x k) + (u - a) * x a := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) + 1 ≤ a := by exact_mod_cast Finset.mem_range.1 hk
      rw [show max 0 (min 1 (u - k)) = 1 by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]]
      ring
    · rw [show max 0 (min 1 (u - a)) = u - a by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]]
      ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have hm' : (a : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [show max 0 (min 1 (u - m)) = 0 by
      rw [max_eq_left (min_le_of_right_le (by linarith))]]
    ring

lemma interp_conv (x : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu0 : 0 ≤ u) (hun : u ≤ n) :
    ∃ a : ℕ, a + 1 ≤ n ∧ (a : ℝ) ≤ u ∧ u ≤ a + 1 ∧
      ∑ k ∈ Finset.range n, x k * max 0 (min 1 (u - k)) =
        (1 - (u - a)) * (∑ k ∈ Finset.range a, x k) +
          (u - a) * (∑ k ∈ Finset.range (a + 1), x k) := by
  set a := min ⌊u⌋₊ (n - 1) with ha
  have ha1 : a + 1 ≤ n := by omega
  have hau : (a : ℝ) ≤ u := by
    have : (a : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le hu0)
  have hua : u ≤ a + 1 := by
    rcases le_total ⌊u⌋₊ (n - 1) with h | h
    · have : a = ⌊u⌋₊ := min_eq_left h
      rw [this]
      exact (Nat.lt_floor_add_one u).le
    · have : a = n - 1 := min_eq_right h
      have hn' : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rw [this, hn']
      exact hun
  refine ⟨a, ha1, hau, hua, ?_⟩
  rw [interp_eq x a u hau hua n (by omega), Finset.sum_range_succ]
  ring

lemma interp_nat (x : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    ∑ k ∈ Finset.range n, x k * max 0 (min 1 ((m : ℝ) - k)) = ∑ k ∈ Finset.range m, x k := by
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have e1 : ∑ k ∈ Finset.range m, x k * max 0 (min 1 ((m : ℝ) - k)) =
      ∑ k ∈ Finset.range m, x k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hk
    rw [show max 0 (min 1 ((m : ℝ) - k)) = 1 by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]]
    ring
  have e2 : ∑ k ∈ Finset.Ico m n, x k * max 0 (min 1 ((m : ℝ) - k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : (m : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    rw [show max 0 (min 1 ((m : ℝ) - k)) = 0 by
      rw [max_eq_left (min_le_of_right_le (by linarith))]]
    ring
  rw [e1, e2, add_zero]

lemma walkPath_one {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkPath X n ω one = (∑ k ∈ Finset.range n, X k ω) / Real.sqrt n := by
  show walkInterp X n ω (n * (1 : ℝ)) / Real.sqrt n = _
  rw [mul_one]
  unfold walkInterp
  rw [interp_nat (fun k => X k ω) n n le_rfl]

lemma Gf_walkPath {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Gf (walkPath X n ω) = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun m => (∑ k ∈ Finset.range n, X k ω - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ t, walkPath X 0 ω t = 0 := fun t => by
      simp [walkPath, walkInterp]
    unfold Gf
    simp only [h0, sub_zero, ciSup_const]
    simp
  · set T := (Finset.range n).sum (fun k => X k ω) with hT
    apply le_antisymm
    · unfold Gf
      refine ciSup_le fun t => ?_
      have ht0 : (0 : ℝ) ≤ n * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
      have htn : (n : ℝ) * (t : ℝ) ≤ n := by
        have := t.2.2
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      obtain ⟨a, ha1, hau, hua, he⟩ := interp_conv (fun k => X k ω) n hn _ ht0 htn
      have hval : walkPath X n ω one - walkPath X n ω t =
          (1 - ((n : ℝ) * t - a)) * ((T - ∑ k ∈ Finset.range a, X k ω) / Real.sqrt n)
          + ((n : ℝ) * t - a) * ((T - ∑ k ∈ Finset.range (a + 1), X k ω) / Real.sqrt n) := by
        rw [walkPath_one]
        show T / Real.sqrt n - walkInterp X n ω (n * (t : ℝ)) / Real.sqrt n = _
        unfold walkInterp
        rw [he]
        ring
      have hA : (T - ∑ k ∈ Finset.range a, X k ω) / Real.sqrt n ≤ (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one fun m => (T - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n :=
        Finset.le_sup' (fun m => (T - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n)
          (Finset.mem_range.2 (by omega))
      have hB : (T - ∑ k ∈ Finset.range (a + 1), X k ω) / Real.sqrt n ≤
          (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one fun m => (T - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n :=
        Finset.le_sup' (fun m => (T - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n)
          (Finset.mem_range.2 (by omega))
      rw [hval]
      have h1 := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 1 - ((n : ℝ) * t - a) by linarith)
      have h2 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ (n : ℝ) * t - a by linarith)
      linarith
    · refine Finset.sup'_le _ _ fun m hm => ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      let t : Set.Icc (0 : ℝ) 1 := ⟨(m : ℝ) / n, div_nonneg (Nat.cast_nonneg _) hnpos.le,
        (div_le_one hnpos).2 hmn'⟩
      have hval : walkPath X n ω one - walkPath X n ω t =
          (T - ∑ k ∈ Finset.range m, X k ω) / Real.sqrt n := by
        rw [walkPath_one]
        show T / Real.sqrt n - walkInterp X n ω (n * ((m : ℝ) / n)) / Real.sqrt n = _
        rw [mul_div_cancel₀ _ hnpos.ne']
        unfold walkInterp
        rw [interp_nat (fun k => X k ω) n m hmn]
        ring
      rw [← hval]
      exact le_ciSup (bdd _) t


lemma Gf_brownianPath {Ω' : Type*} {B : ℝ≥0 → Ω' → ℝ} (ω : Ω')
    (hBc : Continuous fun t => B t ω) :
    Gf (brownianPath B ω) = ScheduledQueue.Diffusion.reflectedAtOne B ω := by
  unfold Gf brownianPath toPath ScheduledQueue.Diffusion.reflectedAtOne
  rw [dif_pos hBc]
  simp only [ContinuousMap.coe_mk]
  set g : Icc (0 : ℝ≥0) 1 → ℝ := fun u => B u ω with hg
  have hone : (⟨(one : ℝ), one.2.1⟩ : ℝ≥0) = 1 := by ext; simp [one]
  rw [hone]
  -- reindex
  let φ : Icc (0 : ℝ≥0) 1 → Icc (0 : ℝ) 1 := fun u => ⟨(u : ℝ), u.1.2, by
    have := u.2.2; exact_mod_cast this⟩
  have hφ : Function.Surjective φ := by
    intro t
    refine ⟨⟨⟨t, t.2.1⟩, ⟨bot_le, ?_⟩⟩, rfl⟩
    show (⟨t, t.2.1⟩ : ℝ≥0) ≤ 1
    exact_mod_cast t.2.2
  have hcomp : ∀ u, (⟨((φ u : Icc (0 : ℝ) 1) : ℝ), (φ u).2.1⟩ : ℝ≥0) = (u : ℝ≥0) := by
    intro u; rfl
  rw [← hφ.iSup_comp]
  simp only [hcomp]
  have hbdd : BddBelow (Set.range g) := by
    have : IsCompact (Set.range g) := by
      have hc : Continuous g := hBc.comp continuous_subtype_val
      have : CompactSpace (Icc (0 : ℝ≥0) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
      exact isCompact_range hc
    exact this.bddBelow
  have : Nonempty (Icc (0 : ℝ≥0) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply le_antisymm
  · refine ciSup_le fun u => ?_
    have := ciInf_le hbdd u
    show B 1 ω - g u ≤ _
    linarith
  · show B 1 ω - ⨅ u, g u ≤ ⨆ u, (B 1 ω - g u)
    have hb2 : BddAbove (Set.range fun u => B 1 ω - g u) := by
      obtain ⟨c, hc⟩ := hbdd
      refine ⟨B 1 ω - c, ?_⟩
      rintro _ ⟨u, rfl⟩
      have := hc ⟨u, rfl⟩
      simp only at this ⊢; linarith
    have hle : B 1 ω - ⨆ u, (B 1 ω - g u) ≤ ⨅ u, g u := by
      refine le_ciInf fun u => ?_
      have : B 1 ω - g u ≤ ⨆ u, (B 1 ω - g u) := le_ciSup hb2 u
      linarith
    linarith


lemma sum_rev (f : ℕ → ℝ) (n : ℕ) : ∀ m, m ≤ n →
    ∑ k ∈ Finset.range m, f (n - (k + 1)) =
      ∑ k ∈ Finset.range n, f k - ∑ k ∈ Finset.range (n - m), f k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have e : n - m = (n - (m + 1)) + 1 := by omega
    rw [e, Finset.sum_range_succ]
    have e2 : n - (m + 1) = n - (m + 1) := rfl
    ring

/-- the evaluation functional used for the reversal identity. -/
noncomputable def Fv (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun m => ∑ k ∈ Finset.range m, (if h : k < n then x ⟨k, h⟩ else 0)

lemma measurable_Fv (n : ℕ) : Measurable (Fv n) := by
  unfold Fv
  apply Finset.measurable_range_sup''
  intro m _
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h : k < n
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

lemma Fv_fwd {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Fv n (fun k : Fin n => X k ω) = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun m => ∑ k ∈ Finset.range m, X k ω := by
  unfold Fv
  refine Finset.sup'_congr _ rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
  have : k < n := by
    have := Finset.mem_range.1 hm; have := Finset.mem_range.1 hk; omega
  simp [this]

lemma Fv_rev {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Fv n (fun k : Fin n => X (Fin.rev k) ω) = (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one
      fun m => (∑ k ∈ Finset.range n, X k ω - ∑ k ∈ Finset.range m, X k ω) := by
  unfold Fv
  have hterm : ∀ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range m,
      (if h : k < n then X ((Fin.rev ⟨k, h⟩ : Fin n) : ℕ) ω else 0) =
      ∑ k ∈ Finset.range n, X k ω - ∑ k ∈ Finset.range (n - m), X k ω := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [← sum_rev (fun k => X k ω) n m hmn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k < n := by have := Finset.mem_range.1 hk; omega
    simp [this, Fin.val_rev]
  rw [Finset.sup'_congr _ rfl hterm]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    exact Finset.le_sup' (fun m => ∑ k ∈ Finset.range n, X k ω - ∑ k ∈ Finset.range m, X k ω)
      (Finset.mem_range.2 (by omega))
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have := Finset.le_sup' (fun m => ∑ k ∈ Finset.range n, X k ω -
      ∑ k ∈ Finset.range (n - m), X k ω) (Finset.mem_range.2 (show n - m < n + 1 by omega))
    simp only [Nat.sub_sub_self hmn] at this
    exact this

lemma rev_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (n : ℕ) :
    IdentDistrib (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun m => (∑ k ∈ Finset.range n, X k ω - ∑ k ∈ Finset.range m, X k ω))
      (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun m => ∑ k ∈ Finset.range m, X k ω) P P := by
  have h1 : iIndepFun (fun k : Fin n => X (Fin.rev k)) P :=
    hindep.precomp (g := fun k : Fin n => ((Fin.rev k : Fin n) : ℕ))
      (fun a b hab => by
        have : Fin.rev a = Fin.rev b := Fin.ext hab
        exact Fin.rev_injective this)
  have h2 : iIndepFun (fun k : Fin n => X k) P :=
    hindep.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective
  have hpi := IdentDistrib.pi (fun k : Fin n => (hident (Fin.rev k)).trans (hident k).symm) h1 h2
  have hc := hpi.comp (measurable_Fv n)
  convert hc using 1
  · funext ω; exact (Fv_rev X n ω).symm
  · funext ω; exact (Fv_fwd X n ω).symm


lemma sup'_mul {ι : Type*} (s : Finset ι) (H : s.Nonempty) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * s.sup' H f = s.sup' H (fun i => c * f i) := by
  rw [Finset.apply_sup'_eq_sup'_comp H (fun x => c * x) (fun x y => mul_max_of_nonneg x y hc)]
  rfl

lemma tendstoInDistribution_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : Type*} {l : Filter ι} {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X l Z (fun _ => P) P') (hY : ∀ i, AEMeasurable (Y i) P)
    (hmap : ∀ i, P.map (Y i) = P.map (X i)) :
    TendstoInDistribution Y l Z (fun _ => P) P' := by
  refine ⟨hY, h.aemeasurable_limit, ?_⟩
  have e : (fun i => (⟨P.map (Y i), Measure.isProbabilityMeasure_map (hY i)⟩ :
      ProbabilityMeasure ℝ)) = fun i => ⟨P.map (X i),
        Measure.isProbabilityMeasure_map (h.forall_aemeasurable i)⟩ :=
    funext fun i => Subtype.ext (hmap i)
  rw [e]
  exact h.tendsto

/-- a continuous modification of an a.s. continuous process. -/
lemma exists_continuous_modification {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') :
    ∃ C : ℝ≥0 → Ω' → ℝ, IsBrownianReal C P' ∧ (∀ ω, Continuous fun t => C t ω) ∧
      ∀ᵐ ω ∂P', ∀ t, C t ω = B t ω := by
  classical
  set Nul := toMeasurable P' {ω | ¬ Continuous fun t => B t ω} with hNul
  have hNul0 : P' Nul = 0 := by
    rw [hNul, measure_toMeasurable]
    have := hB.cont
    rw [ae_iff] at this
    exact this
  have hae : ∀ᵐ ω ∂P', ω ∉ Nul := measure_eq_zero_iff_ae_notMem.1 hNul0
  have hcont : ∀ ω, Continuous fun t => (if ω ∈ Nul then 0 else B t ω) := by
    intro ω
    by_cases hω : ω ∈ Nul
    · simp only [hω, if_true]; exact continuous_const
    · simp only [hω, if_false]
      by_contra hc
      exact hω (subset_toMeasurable _ _ hc)
  have hpre : IsPreBrownianReal (fun t ω => if ω ∈ Nul then 0 else B t ω) P' :=
    hB.toIsPreBrownianReal.congr fun t => by
      filter_upwards [hae] with ω hω
      simp [hω]
  refine ⟨fun t ω => if ω ∈ Nul then 0 else B t ω,
    { toIsPreBrownianReal := hpre, cont := ae_of_all _ hcont }, hcont, ?_⟩
  filter_upwards [hae] with ω hω t
  simp [hω]

end SQWM

open SQWM ScheduledQueue.Diffusion in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') :
    TendstoInDistribution
      (fun n : ℕ => fun ω => (Real.sqrt n)⁻¹ *
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m => ∑ k ∈ Finset.range m, X k ω))
      atTop (fun ω' => Real.sqrt (variance (X 0) P) * reflectedAtOne B ω') (fun _ => P) P' := by
  obtain ⟨C, hC, hCc, hCB⟩ := exists_continuous_modification hB
  have hrefl : (fun ω' => ScheduledQueue.Diffusion.reflectedAtOne C ω') =ᵐ[P']
      fun ω' => ScheduledQueue.Diffusion.reflectedAtOne B ω' := by
    filter_upwards [hCB] with ω hω
    unfold ScheduledQueue.Diffusion.reflectedAtOne
    simp only [hω]
  have hvar_eq : variance (X 0) P = ∫ ω, X 0 ω ^ 2 ∂P :=
    variance_of_integral_eq_zero (hmeas 0).aemeasurable hmean
  set v := variance (X 0) P with hv
  have hsum_meas : ∀ m : ℕ, Measurable fun ω => ∑ k ∈ Finset.range m, X k ω :=
    fun m => Finset.measurable_sum _ fun k _ => hmeas k
  have hterm_meas : ∀ n : ℕ, Measurable fun ω => (Real.sqrt n)⁻¹ *
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m => ∑ k ∈ Finset.range m, X k ω) := fun n =>
    (Finset.measurable_range_sup'' fun m _ => hsum_meas m).const_mul _
  rcases (variance_nonneg (X 0) P).eq_or_lt with hv0 | hvpos
  · -- degenerate case: the walk vanishes almost surely
    have hX0 : ∀ k, ∀ᵐ ω ∂P, X k ω = 0 := by
      intro k
      have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
        have := ae_eq_integral_of_variance_eq_zero hL2 hv0.symm
        filter_upwards [this] with ω hω
        rw [hω]; exact hmean
      have hm : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
      have : P {ω | X k ω ≠ 0} = P {ω | X 0 ω ≠ 0} := (hident k).measure_mem_eq hm
      rw [ae_iff] at h0 ⊢
      rw [this]; exact h0
    have hall : ∀ᵐ ω ∂P, ∀ k, X k ω = 0 := ae_all_iff.2 hX0
    have hconst : TendstoInDistribution (fun (n : ℕ) (_ : Ω) => (0 : ℝ)) atTop
        (fun _ : Ω' => (0 : ℝ)) (fun _ => P) P' := by
      refine tendstoInDistribution_of_identDistrib 0 (fun _ => IdentDistrib.refl aemeasurable_const) ?_
      exact ⟨aemeasurable_const, aemeasurable_const, by simp [Measure.map_const]⟩
    refine hconst.congr (fun n => ?_) ?_
    · filter_upwards [hall] with ω hω
      simp only [hω, Finset.sum_const_zero]
      simp
    · refine ae_of_all _ fun ω => ?_
      show 0 = √v * _
      rw [hv, ← hv0, Real.sqrt_zero, zero_mul]
  · -- nondegenerate case: normalize and apply Donsker
    set σ := Real.sqrt v with hσ
    have hσpos : 0 < σ := Real.sqrt_pos.2 hvpos
    set Y : ℕ → Ω → ℝ := fun k ω => σ⁻¹ * X k ω with hY
    have hYm : ∀ k, Measurable (Y k) := fun k => (hmeas k).const_mul _
    have hYind : iIndepFun Y P :=
      hindep.comp (fun _ x => σ⁻¹ * x) (fun _ => measurable_const.mul measurable_id)
    have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k =>
      (hident k).comp (measurable_const.mul measurable_id)
    have hint2 : Integrable (fun ω => X 0 ω ^ 2) P := hL2.integrable_sq
    have hYint : Integrable (fun ω => Y 0 ω ^ 2) P := by
      have : (fun ω => Y 0 ω ^ 2) = fun ω => (σ⁻¹) ^ 2 * X 0 ω ^ 2 := by
        funext ω; simp only [hY]; ring
      rw [this]; exact hint2.const_mul _
    have hYmean : ∫ ω, Y 0 ω ∂P = 0 := by
      simp only [hY]; rw [integral_const_mul, hmean, mul_zero]
    have hYvar : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
      have : (fun ω => Y 0 ω ^ 2) = fun ω => (σ⁻¹) ^ 2 * X 0 ω ^ 2 := by
        funext ω; simp only [hY]; ring
      rw [this, integral_const_mul, ← hvar_eq, inv_pow, hσ, Real.sq_sqrt hvpos.le]
      exact inv_mul_cancel₀ hvpos.ne'
    have hD := (DurrettProbability.donsker hYm hYind hYid hYint hYmean hYvar hC hCc).continuous_comp
      continuous_Gf
    -- the reversed functional of the walk
    have hD1 : TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m => ∑ k ∈ Finset.range n, Y k ω - ∑ k ∈ Finset.range m, Y k ω)) atTop
        (fun ω' => ScheduledQueue.Diffusion.reflectedAtOne C ω') (fun _ => P) P' := by
      refine hD.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · simp only [Function.comp_apply]
        rw [Gf_walkPath, sup'_mul _ _ _ (inv_nonneg.2 (Real.sqrt_nonneg _))]
        refine Finset.sup'_congr _ rfl fun m _ => ?_
        rw [div_eq_inv_mul]
      · simp only [Function.comp_apply]
        exact Gf_brownianPath ω (hCc ω)
    -- transfer through the reversal identity
    have hD2 : TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m => ∑ k ∈ Finset.range m, Y k ω)) atTop
        (fun ω' => ScheduledQueue.Diffusion.reflectedAtOne C ω') (fun _ => P) P' := by
      refine tendstoInDistribution_of_map_eq hD1 (fun n => ?_) (fun n => ?_)
      · exact ((Finset.measurable_range_sup'' fun m _ =>
          Finset.measurable_sum _ fun k _ => hYm k).const_mul _).aemeasurable
      · have := (rev_identDistrib hYind hYid n).comp (measurable_const_mul (Real.sqrt n)⁻¹)
        exact this.map_eq.symm
    have hD3 := hD2.continuous_comp (continuous_const_mul σ)
    refine hD3.congr (fun n => ae_of_all _ fun ω => ?_) ?_
    · simp only [Function.comp_apply]
      rw [← mul_assoc, mul_comm σ, mul_assoc, sup'_mul _ _ _ hσpos.le]
      congr 1
      refine Finset.sup'_congr _ rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hY]
      field_simp
    · filter_upwards [hrefl] with ω hω
      simp only [Function.comp_apply, hω]
