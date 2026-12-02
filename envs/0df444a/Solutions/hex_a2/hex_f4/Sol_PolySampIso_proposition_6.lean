-- Prove2me | solution 1 for PolySampIso.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:31:09.207051+00:00
-- url     : https://prove2.me/submissions/263428a1-1950-4911-8503-79fb8fdef7df

import Mathlib
import Definitions.hex_a7.hex_7c.Def_PolySampIso_Divergences
import Definitions.hex_c8.hex_0f.Def_TierneyMH_Shared_mhKernel

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PolySampIso.Dev.P6

lemma tv_le_of_common {α : Type*} [MeasurableSpace α] (μ ν lam : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure lam]
    (h1 : lam ≤ μ) (h2 : lam ≤ ν) : tvDist μ ν ≤ 1 - lam.real Set.univ := by
  unfold tvDist
  have : Nonempty {B : Set α // MeasurableSet B} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply ciSup_le
  rintro ⟨B, hB⟩
  have key : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], lam ≤ ρ →
      ρ.real B - lam.real B ≤ 1 - lam.real Set.univ := by
    intro ρ _ h
    have hc : lam.real Bᶜ ≤ ρ.real Bᶜ := by
      simp only [Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (h _)
    have e1 : ρ.real B + ρ.real Bᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hB]; simp
    have e2 : lam.real B + lam.real Bᶜ = lam.real Set.univ := by
      rw [measureReal_add_measureReal_compl hB]
    linarith
  have a1 := key μ h1
  have a2 := key ν h2
  have l1 : lam.real B ≤ μ.real B := ENNReal.toReal_mono (measure_ne_top _ _) (h1 _)
  have l2 : lam.real B ≤ ν.real B := ENNReal.toReal_mono (measure_ne_top _ _) (h2 _)
  rw [abs_le]; constructor <;> linarith

lemma overlap_le_tv {α : Type*} [MeasurableSpace α] (ref : Measure α) [SigmaFinite ref]
    (u v : α → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v)
    [IsProbabilityMeasure (ref.withDensity u)] [IsProbabilityMeasure (ref.withDensity v)] :
    1 - tvDist (ref.withDensity u) (ref.withDensity v) ≤
      (∫⁻ x, min (u x) (v x) ∂ref).toReal := by
  set μ := ref.withDensity u
  set ν := ref.withDensity v
  set B : Set α := {x | v x < u x} with hBdef
  have hB : MeasurableSet B := measurableSet_lt hv hu
  have hmin : ∫⁻ x, min (u x) (v x) ∂ref = ν B + μ Bᶜ := by
    rw [withDensity_apply _ hB, withDensity_apply _ hB.compl,
      ← lintegral_add_compl _ hB]
    congr 1
    · apply setLIntegral_congr_fun hB
      intro x hx; exact min_eq_right (le_of_lt hx)
    · apply setLIntegral_congr_fun hB.compl
      intro x hx; exact min_eq_left (not_lt.mp hx)
  have hfin : ν B + μ Bᶜ ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  rw [hmin, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have e1 : μ.real B + μ.real Bᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hB]; simp
  have hle : |μ.real B - ν.real B| ≤ tvDist μ ν := by
    unfold tvDist
    apply le_ciSup (f := fun B : {B : Set α // MeasurableSet B} => |μ.real B.1 - ν.real B.1|)
      ⟨1, ?_⟩ ⟨B, hB⟩
    rintro _ ⟨⟨C, hC⟩, rfl⟩
    have := measureReal_le_one (μ := μ) (s := C)
    have := measureReal_le_one (μ := ν) (s := C)
    have := measureReal_nonneg (μ := μ) (s := C)
    have := measureReal_nonneg (μ := ν) (s := C)
    show |μ.real C - ν.real C| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have := (abs_le.mp hle)
  show 1 - tvDist μ ν ≤ ν.real B + μ.real Bᶜ
  linarith [this.1, this.2]

end PolySampIso.Dev.P6
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PolySampIso.Dev.P6

lemma tv_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist; congr 1; funext B; exact abs_sub_comm _ _

lemma main {Z : Type*} [MeasurableSpace Z] (ref : Measure Z) [SigmaFinite ref]
    (p : Z → Z → ℝ≥0) (hp : Measurable (Function.uncurry p))
    (hpm : ∀ z, ∫⁻ z', (p z z' : ℝ≥0∞) ∂ref = 1)
    (f : Z → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (z w : Z) (hz : 0 < f z) (hw : 0 < f w) (hzw : f z ≤ f w) :
    let P : Kernel Z Z := Kernel.withDensity (Kernel.const Z ref) fun z z' => (p z z' : ℝ≥0∞)
    let a : Z × Z → ℝ≥0∞ := fun q => ENNReal.ofReal (min 1 (f q.2 / f q.1))
    let M : Kernel Z Z := TierneyMH.Shared.mhKernel P a
    let Acc : Z → ℝ := fun z => ∫ z', min 1 (f z' / f z) ∂(P z)
    tvDist (M z) (M w) ≤ tvDist (P z) (P w) + 1 - Acc w := by
  intro P a M Acc
  have hpe : Measurable (Function.uncurry fun z z' => (p z z' : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp hp
  have hpz : ∀ z, Measurable fun y => (p z y : ℝ≥0∞) := fun z =>
    (measurable_coe_nnreal_ennreal.comp (hp.comp measurable_prodMk_left))
  have hPz : ∀ z, P z = ref.withDensity (fun y => (p z y : ℝ≥0∞)) := by
    intro z
    show (Kernel.withDensity (Kernel.const Z ref) fun z z' => (p z z' : ℝ≥0∞)) z = _
    rw [Kernel.withDensity_apply _ hpe, Kernel.const_apply]
  have hprob : ∀ z, IsProbabilityMeasure (P z) := by
    intro z; constructor; rw [hPz, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hpm z
  have haeq : ∀ z y, a (z, y) = ENNReal.ofReal (min 1 (f y / f z)) := fun _ _ => rfl
  have ham : ∀ z, Measurable fun y => a (z, y) := by
    intro z
    simp only [haeq]
    exact (Measurable.min measurable_const (hf.div_const _)).ennreal_ofReal
  have hale : ∀ z y, a (z, y) ≤ 1 := by
    intro z y; simp only [haeq]
    exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
  have hamE : Measurable (Function.uncurry fun z y => a (z, y)) := by
    show Measurable fun q : Z × Z => a q
    exact (Measurable.min measurable_const (hf.comp measurable_snd |>.div (hf.comp measurable_fst))).ennreal_ofReal
  have hrm : Measurable (Function.uncurry fun (x : Z) (_ : Z) => ∫⁻ u, (1 - a (x, u)) ∂(P x)) := by
    have h1 : Measurable fun q : Z × Z => 1 - a q :=
      measurable_const.sub (by
        show Measurable fun q : Z × Z => a q
        exact hamE)
    have := h1.lintegral_kernel_prod_right' (κ := P)
    exact this.comp measurable_fst
  have hMz : ∀ z, M z = (P z).withDensity (fun y => a (z, y)) +
      (∫⁻ u, (1 - a (z, u)) ∂(P z)) • Measure.dirac z := by
    intro z
    show (TierneyMH.Shared.mhKernel P a) z = _
    unfold TierneyMH.Shared.mhKernel
    rw [Kernel.coe_add, Pi.add_apply, Kernel.withDensity_apply _ hamE, Kernel.withDensity_apply _ hrm]
    simp [Kernel.id_apply]
  have hMuniv : ∀ z, M z Set.univ = 1 := by
    intro z
    rw [hMz]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← lintegral_add_left (ham z)]
    have : ∀ y, a (z, y) + (1 - a (z, y)) = 1 := fun y => add_tsub_cancel_of_le (hale z y)
    simp only [this]
    simp
  haveI hMp : ∀ z, IsProbabilityMeasure (M z) := fun z => ⟨hMuniv z⟩
  haveI := hprob z
  haveI := hprob w
  have hMge : ∀ z, ref.withDensity (fun y => (p z y : ℝ≥0∞) * a (z, y)) ≤ M z := by
    intro z
    rw [hMz, hPz, ← withDensity_mul _ (hpz z) (ham z)]
    exact Measure.le_add_right le_rfl
  have hazw : ∀ y, a (w, y) ≤ a (z, y) := by
    intro y
    simp only [haeq]
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min_left
    exact div_le_div_of_nonneg_left (hf0 y) hz hzw
  set g : Z → ℝ≥0∞ := fun y => min (p z y : ℝ≥0∞) (p w y) * a (w, y) with hg
  have hgm : Measurable g := ((hpz z).min (hpz w)).mul (ham w)
  have hlz : ref.withDensity g ≤ M z := by
    refine le_trans (withDensity_mono (Filter.Eventually.of_forall fun y => ?_)) (hMge z)
    exact mul_le_mul' (min_le_left _ _) (hazw y)
  have hlw : ref.withDensity g ≤ M w := by
    refine le_trans (withDensity_mono (Filter.Eventually.of_forall fun y => ?_)) (hMge w)
    exact mul_le_mul' (min_le_right _ _) le_rfl
  have hfin : IsFiniteMeasure (ref.withDensity g) :=
    isFiniteMeasure_of_le (M z) hlz
  have h1 := tv_le_of_common (M z) (M w) (ref.withDensity g) hlz hlw
  have iz : IsProbabilityMeasure (ref.withDensity fun y => (p z y : ℝ≥0∞)) := hPz z ▸ hprob z
  have iw : IsProbabilityMeasure (ref.withDensity fun y => (p w y : ℝ≥0∞)) := hPz w ▸ hprob w
  have h2 := overlap_le_tv ref (fun y => (p z y : ℝ≥0∞)) (fun y => (p w y : ℝ≥0∞)) (hpz z) (hpz w)
  have hX : (ref.withDensity g) Set.univ = ∫⁻ y, g y ∂ref := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hXfin : ∫⁻ y, g y ∂ref ≠ ∞ := hX ▸ measure_ne_top _ _
  have hreal : (ref.withDensity g).real Set.univ = (∫⁻ y, g y ∂ref).toReal := by
    simp only [Measure.real, hX]
  set R : ℝ≥0∞ := ∫⁻ y, (p w y : ℝ≥0∞) * (1 - a (w, y)) ∂ref with hR
  have hCX : ∫⁻ y, min (p z y : ℝ≥0∞) (p w y) ∂ref ≤ ∫⁻ y, g y ∂ref + R := by
    rw [hR, ← lintegral_add_left hgm]
    apply lintegral_mono
    intro y
    have e : min (p z y : ℝ≥0∞) (p w y) =
        min (p z y : ℝ≥0∞) (p w y) * a (w, y) + min (p z y : ℝ≥0∞) (p w y) * (1 - a (w, y)) := by
      rw [← mul_add, add_tsub_cancel_of_le (hale w y), mul_one]
    calc min (p z y : ℝ≥0∞) (p w y)
        = min (p z y : ℝ≥0∞) (p w y) * a (w, y) +
            min (p z y : ℝ≥0∞) (p w y) * (1 - a (w, y)) := e
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' (min_le_right _ _) le_rfl)
  have hm1 : Measurable fun y => 1 - a (w, y) := measurable_const.sub (ham w)
  have hRL : R + ∫⁻ y, a (w, y) ∂(P w) = 1 := by
    have : R = ∫⁻ y, (1 - a (w, y)) ∂(P w) := by
      rw [hR, hPz w, lintegral_withDensity_eq_lintegral_mul _ (hpz w) hm1]
      rfl
    rw [this, ← lintegral_add_left hm1]
    have : ∀ y, (1 - a (w, y)) + a (w, y) = 1 := fun y => tsub_add_cancel_of_le (hale w y)
    simp only [this]
    simp
  have hLle : ∫⁻ y, a (w, y) ∂(P w) ≤ 1 := by
    rw [← hRL]; exact le_add_self
  have hRfin : R ≠ ∞ := by
    intro h; rw [h] at hRL; simp at hRL
  have hAcc : Acc w = (∫⁻ y, a (w, y) ∂(P w)).toReal := by
    show ∫ z', min 1 (f z' / f w) ∂(P w) = _
    refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).trans ?_
    · exact Filter.Eventually.of_forall fun y => le_min zero_le_one (div_nonneg (hf0 _) hw.le)
    · exact ((Measurable.min measurable_const (hf.div_const _))).aestronglyMeasurable
    · rfl
  have hRreal : R.toReal = 1 - Acc w := by
    have := congrArg ENNReal.toReal hRL
    rw [ENNReal.toReal_add hRfin (ne_top_of_le_ne_top ENNReal.one_ne_top hLle)] at this
    simp at this
    rw [hAcc]; linarith
  have h3 : (∫⁻ y, min (p z y : ℝ≥0∞) (p w y) ∂ref).toReal ≤
      (∫⁻ y, g y ∂ref).toReal + R.toReal := by
    rw [← ENNReal.toReal_add hXfin hRfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXfin, hRfin⟩) hCX
  rw [hreal] at h1
  rw [← hPz z, ← hPz w] at h2
  linarith

end PolySampIso.Dev.P6
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PolySampIso

theorem chk_proposition_6 {Z : Type*} [MeasurableSpace Z] (ref : Measure Z) [SigmaFinite ref]
    (p : Z → Z → ℝ≥0) (hp : Measurable (Function.uncurry p))
    (hpsymm : ∀ z z', p z z' = p z' z) (hpm : ∀ z, ∫⁻ z', (p z z' : ℝ≥0∞) ∂ref = 1)
    (f : Z → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∫⁻ z, ENNReal.ofReal (f z) ∂ref = 1)
    (z w : Z) (hz : 0 < f z) (hw : 0 < f w) :
    let P : Kernel Z Z := Kernel.withDensity (Kernel.const Z ref) fun z z' => (p z z' : ℝ≥0∞)
    let a : Z × Z → ℝ≥0∞ := fun q => ENNReal.ofReal (min 1 (f q.2 / f q.1))
    let M : Kernel Z Z := TierneyMH.Shared.mhKernel P a
    let Acc : Z → ℝ := fun z => ∫ z', min 1 (f z' / f z) ∂(P z)
    tvDist (M z) (M w) ≤ tvDist (P z) (P w) + 1 - min (Acc z) (Acc w) := by
  intro P a M Acc
  rcases le_total (f z) (f w) with h | h
  · have hm := Dev.P6.main ref p hp hpm f hf hf0 z w hz hw h
    have : Acc w ≥ min (Acc z) (Acc w) := min_le_right _ _
    simp only [] at hm
    linarith
  · have hm := Dev.P6.main ref p hp hpm f hf hf0 w z hw hz h
    have : Acc z ≥ min (Acc z) (Acc w) := min_le_left _ _
    simp only [] at hm
    rw [Dev.P6.tv_comm (M w) (M z), Dev.P6.tv_comm (P w) (P z)] at hm
    linarith

end PolySampIso
end

theorem solution : type_of% @PolySampIso.chk_proposition_6 := @PolySampIso.chk_proposition_6
