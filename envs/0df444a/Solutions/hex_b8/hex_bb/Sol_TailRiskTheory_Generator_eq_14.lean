-- Prove2me | solution 1 for TailRiskTheory.Generator.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T01:11:27.362047+00:00
-- url     : https://prove2.me/submissions/b01291f8-3fd6-4373-82c9-3029f63de545

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open TailRiskTheory.Generator

/-- For `X ∈ L∞`, the CDF vanishes strictly below the essential infimum. -/
lemma essInfRV_distFn_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : X ∈ Linf P) :
    ∀ x : ℝ, x < essInfRV P X → distFn P X x = 0 := by
  let S : Set ℝ := {y : ℝ | 0 < distFn P X y}
  have hbdd : BddBelow S := by
    rcases hX.2 with ⟨C, hC⟩
    refine ⟨-(|C| + 1), ?_⟩
    intro y hy
    change 0 < distFn P X y at hy
    by_contra hylt
    have hylt' : y < -(|C| + 1) := lt_of_not_ge hylt
    have hC' : ∀ᵐ ω ∂P, |X ω| ≤ |C| + 1 :=
      hC.mono (fun ω hω => by linarith [le_abs_self C, neg_le_abs C])
    rw [ae_iff] at hC'
    have hsub : {ω : Ω | X ω ≤ y} ⊆ {ω : Ω | ¬ |X ω| ≤ |C| + 1} := by
      intro ω hω
      change X ω ≤ y at hω
      intro habs
      have hlow : -(|C| + 1) ≤ X ω := neg_le_of_abs_le habs
      linarith
    have hnull : P {ω : Ω | X ω ≤ y} = 0 := measure_mono_null hsub hC'
    have hzero : distFn P X y = 0 := by
      simp [distFn, Measure.real, hnull]
    linarith
  intro x hx
  have hxnot : x ∉ S := by
    intro hxs
    have hle : essInfRV P X ≤ x := by
      simpa [essInfRV, S] using (csInf_le hbdd hxs)
    exact (not_le_of_gt hx) hle
  have hnlt : ¬ 0 < distFn P X x := by
    simpa [S] using hxnot
  exact le_antisymm (le_of_not_gt hnlt) measureReal_nonneg

/-- The CDF of `e·B + Z·(1-B)` when `B ~ Bern(p)` is independent of `Z`. -/
lemma distFn_bern_mix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p e : ℝ) (Z B : Ω → ℝ)
    (hZ : Z ∈ Linf P) (hB : IsBernoulli P p B) (hind : IndepFun B Z P) (x : ℝ) :
    distFn P (fun ω => e * B ω + Z ω * (1 - B ω)) x =
      (if e ≤ x then p else 0) + (1 - p) * distFn P Z x := by
  let A : Set Ω := {ω | B ω = 1}
  let A0 : Set Ω := {ω | B ω = 0}
  let Zx : Set Ω := {ω | Z ω ≤ x}
  have hAm : MeasurableSet A := hB.1 (measurableSet_singleton (1 : ℝ))
  have hA0m : MeasurableSet A0 := hB.1 (measurableSet_singleton (0 : ℝ))
  have hZxm : MeasurableSet Zx := measurableSet_le hZ.1 measurable_const
  have hA0_eq : A0 = Aᶜ := by
    ext ω
    simp only [A0, A, Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · intro h ω1
      rw [ω1] at h
      norm_num at h
    · intro hn
      rcases hB.2.1 ω with h0 | h1
      · exact h0
      · exact False.elim (hn h1)
  have hPA : P.real A = p := by
    simpa [A] using hB.2.2
  have hPA0 : P.real A0 = 1 - p := by
    have hadd := measureReal_add_measureReal_compl (μ := P) hAm
    rw [hPA] at hadd
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    rw [huniv] at hadd
    rw [hA0_eq]
    linarith
  have hW : ∀ ω, e * B ω + Z ω * (1 - B ω) = if B ω = 1 then e else Z ω := by
    intro ω
    rcases hB.2.1 ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hset : {ω : Ω | e * B ω + Z ω * (1 - B ω) ≤ x} =
      (if e ≤ x then A else ∅) ∪ (A0 ∩ Zx) := by
    ext ω
    change (e * B ω + Z ω * (1 - B ω) ≤ x) ↔ ω ∈ (if e ≤ x then A else ∅) ∪ (A0 ∩ Zx)
    rw [hW ω]
    by_cases h1 : B ω = 1
    · simp [h1, A, A0]
    · have h0 : B ω = 0 := by
        rcases hB.2.1 ω with hz | ho
        · exact hz
        · exact False.elim (h1 ho)
      simp [h0, A, A0, Zx]
  have hdisj : Disjoint (if e ≤ x then A else ∅) (A0 ∩ Zx) := by
    by_cases hex : e ≤ x
    · simp only [if_pos hex]
      rw [Set.disjoint_left]
      intro ω hωA hω
      have hnotA : ω ∉ A := by simpa [hA0_eq] using hω.1
      exact hnotA hωA
    · simp [hex]
  have hm := hind.measure_inter_preimage_eq_mul ({0} : Set ℝ) (Set.Iic x)
      (measurableSet_singleton (0 : ℝ)) measurableSet_Iic
  have hA0_inter : P.real (A0 ∩ Zx) = (1 - p) * distFn P Z x := by
    change (P (A0 ∩ Zx)).toReal = (1 - p) * distFn P Z x
    have hm' : P ((fun ω => B ω) ⁻¹' ({0} : Set ℝ) ∩ (fun ω => Z ω) ⁻¹' Set.Iic x) =
        P ((fun ω => B ω) ⁻¹' ({0} : Set ℝ)) * P ((fun ω => Z ω) ⁻¹' Set.Iic x) := hm
    change (P (((fun ω => B ω) ⁻¹' ({0} : Set ℝ)) ∩ ((fun ω => Z ω) ⁻¹' Set.Iic x))).toReal = _
    rw [hm', ENNReal.toReal_mul]
    change P.real A0 * distFn P Z x = (1 - p) * distFn P Z x
    rw [hPA0]
  change P.real {ω : Ω | e * B ω + Z ω * (1 - B ω) ≤ x} =
      (if e ≤ x then p else 0) + (1 - p) * distFn P Z x
  rw [hset, measureReal_union hdisj (hA0m.inter hZxm)]
  rw [hA0_inter]
  by_cases hex : e ≤ x
  · simp [hex, hPA]
  · simp [hex]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (Z B : Ω → ℝ) (t : ℝ) (hZ : Z ∈ Linf P) (hB : IsBernoulli P p B)
    (hind : IndepFun B Z P) (ht : t ≤ essInfRV P Z) :
    (∀ x : ℝ, tailDistFn P p (fun ω => t * B ω + Z ω * (1 - B ω)) x =
      tailDistFn P p (fun ω => essInfRV P Z * B ω + Z ω * (1 - B ω)) x) ∧
    IsPTailOf P p (fun ω => essInfRV P Z * B ω + Z ω * (1 - B ω)) Z := by
  let e : ℝ := essInfRV P Z
  have hcdf : ∀ (c : ℝ) (x : ℝ),
      distFn P (fun ω => c * B ω + Z ω * (1 - B ω)) x =
        (if c ≤ x then p else 0) + (1 - p) * distFn P Z x :=
    fun c x => distFn_bern_mix P p c Z B hZ hB hind x
  constructor
  · intro x
    unfold tailDistFn
    rw [hcdf t x, hcdf e x]
    by_cases hxe : e ≤ x
    · have htx : t ≤ x := ht.trans hxe
      simp [hxe, htx]
    · have hxlt : x < e := lt_of_not_ge hxe
      have hF0 : distFn P Z x = 0 := essInfRV_distFn_eq_zero P Z hZ x hxlt
      have hmax : max (-p) 0 = 0 := max_eq_right (by linarith)
      by_cases htx : t ≤ x
      · simp [hxe, htx, hF0, hmax]
      · simp [hxe, htx, hF0, hmax]
  · intro x
    unfold tailDistFn
    rw [hcdf e x]
    by_cases hxe : e ≤ x
    · simp only [if_pos hxe]
      have hden : 0 < 1 - p := by linarith
      have hnonneg : 0 ≤ (1 - p) * distFn P Z x :=
        mul_nonneg (le_of_lt hden) measureReal_nonneg
      have hsimp : p + (1 - p) * distFn P Z x - p = (1 - p) * distFn P Z x := by ring
      rw [hsimp, max_eq_left hnonneg]
      field_simp [ne_of_gt hden]
    · have hxlt : x < e := lt_of_not_ge hxe
      have hF0 : distFn P Z x = 0 := essInfRV_distFn_eq_zero P Z hZ x hxlt
      have hmax : max (-p) 0 = 0 := max_eq_right (by linarith)
      simp [hxe, hF0, hmax]
