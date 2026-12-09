-- Prove2me | solution 1 for DPVerify.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T03:08:18.464701+00:00
-- url     : https://prove2.me/submissions/e541fb35-18da-4537-a334-a848e409b646

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
import Definitions.hex_61.hex_bc.Def_DPVerify_RandAlg
import Definitions.hex_02.hex_21.Def_DPVerify_MaxInfoLE
import Definitions.hex_cd.hex_30.Def_DPVerify_IsOWPGAt

open MeasureTheory MeasurableSpace Set DPVerify
open scoped ENNReal symmDiff

private lemma extend_from_algebra {Y : Type} [mY : MeasurableSpace Y]
    (F : Set (Set Y)) (hF : IsSetAlgebra F) (gen : mY = generateFrom F)
    (ν σ : Measure Y) [IsFiniteMeasure ν] [IsFiniteMeasure σ] {c d : ℝ} (hc : 0 ≤ c)
    (h : ∀ A ∈ F, ν.real A ≤ c * σ.real A + d) (U : Set Y) (hU : MeasurableSet U) :
    ν.real U ≤ c * σ.real U + d := by
  by_contra! hbad
  let η := (ν.real U - (c * σ.real U + d)) / (2 * (c + 1))
  have hp : 0 < η := div_pos (sub_pos.mpr hbad) (by linarith)
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (ν + σ) hF gen
  obtain ⟨O, hOF, hdiff⟩ := dense.approx U hU (measure_ne_top _ _) η hp
  have hm := dense.measurable O hOF
  have hr : (ν + σ).real (U ∆ O) < η := by
    change ((ν + σ) (U ∆ O)).toReal < η
    rw [← ENNReal.toReal_ofReal hp.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hdiff
  rw [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  have e1 := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν) hU.nullMeasurableSet hm.nullMeasurableSet
  have e2 := abs_measureReal_sub_le_measureReal_symmDiff (μ := σ) hm.nullMeasurableSet hU.nullMeasurableSet
  have l1 : ν.real U - ν.real O ≤ ν.real (U ∆ O) := (le_abs_self _).trans e1
  have l2 : σ.real O - σ.real U ≤ σ.real (U ∆ O) := by
    exact (le_abs_self _).trans (by simpa only [symmDiff_comm O U] using e2)
  change ν.real (U ∆ O) + σ.real (U ∆ O) < η at hr
  have ht1 : ν.real U - ν.real O < η := by linarith [measureReal_nonneg (μ := σ) (s := U ∆ O)]
  have ht2 : σ.real O - σ.real U ≤ η := by linarith [measureReal_nonneg (μ := ν) (s := U ∆ O)]
  have ht3 := mul_le_mul_of_nonneg_left ht2 hc
  have eqη : 2 * (c+1) * η = ν.real U - (c * σ.real U + d) := by
    dsimp [η]
    have hn : (2 * (c+1)) ≠ 0 := by linarith
    field_simp [hn]
  have hν := h O hOF
  nlinarith only [ht1, ht3, eqη, hν, hp, mul_nonneg hc hp.le]

private lemma law_measureable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {s : ℕ}
    (A : RandAlg X Y s) (U : Set Y) (hU : MeasurableSet U) :
    Measurable (fun S => A.law S U) := by
  have he : (fun S => A.law S U) =
      fun S => A.P (Prod.mk S ⁻¹' (Function.uncurry A.run ⁻¹' U)) := by
    funext S
    unfold RandAlg.law
    exact Measure.map_apply (A.measurable_run.comp (measurable_const.prodMk measurable_id)) hU
  rw [he]
  exact measurable_measure_prodMk_left (A.measurable_run hU)

private lemma joint_rectangle {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {s : ℕ}
    (A : RandAlg X Y s) (D : ProbabilityMeasure X) (W : Set (Fin s → X)) (U : Set Y)
    (hW : MeasurableSet W) (hU : MeasurableSet U) :
    jointLaw A D (W ×ˢ U) = ∫⁻ S in W, A.law S U ∂(Measure.pi fun _ : Fin s => (D : Measure X)) := by
  let μ : Measure (Fin s → X) := Measure.pi fun _ => (D : Measure X)
  let f : (Fin s → X) × A.Ω → (Fin s → X) × Y := fun q => (q.1,A.run q.1 q.2)
  have hf : Measurable f := measurable_fst.prodMk A.measurable_run
  change (μ.prod A.P).map f (W ×ˢ U) = _
  rw [Measure.map_apply hf (hW.prod hU), Measure.prod_apply (hf (hW.prod hU))]
  rw [← lintegral_indicator hW]
  apply lintegral_congr_ae
  filter_upwards [] with S
  by_cases h : S ∈ W
  · rw [indicator_of_mem h]
    have hr : Measurable (A.run S) := A.measurable_run.comp (measurable_const.prodMk measurable_id)
    rw [RandAlg.law, Measure.map_apply hr hU]
    congr 1
    ext r
    simp [f, h]
  · rw [indicator_of_notMem h]
    have hh : Prod.mk S ⁻¹' (f ⁻¹' (W ×ˢ U)) = ∅ := by
      ext r
      simp [f, h]
    rw [hh, measure_empty]

private lemma joint_prob {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {s : ℕ}
    (A : RandAlg X Y s) (D : ProbabilityMeasure X) :
    IsProbabilityMeasure (jointLaw A D) := by
  unfold jointLaw
  apply Measure.isProbabilityMeasure_map
  exact (measurable_fst.prodMk A.measurable_run).aemeasurable

#print axioms extend_from_algebra
#print axioms law_measureable
#print axioms joint_rectangle
#print axioms joint_prob

private lemma application_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [CountablyGenerated Y] {s : ℕ} (A : RandAlg X Y s) (D : ProbabilityMeasure X)
    (β k d : ℝ) (hβ : 0 ≤ β) (hd : 0 < d) (hd2 : β ≤ d ^ 2)
    (H : MaxInfoLE A D β k) :
    IsOWPGAt A D d k d := by
  classical
  let μ : Measure (Fin s → X) := Measure.pi fun _ => (D : Measure X)
  let σ : Measure Y := (jointLaw A D).map Prod.snd
  let C := ENNReal.ofReal (Real.exp k)
  let Δ := ENNReal.ofReal d
  letI : IsProbabilityMeasure (jointLaw A D) := joint_prob A D
  letI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let F : Set (Set Y) := generateSetAlgebra (countableGeneratingSet Y)
  have fAlg : IsSetAlgebra F := isSetAlgebra_generateSetAlgebra
  have fGen : (inferInstance : MeasurableSpace Y) = generateFrom F := by
    unfold F
    exact (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have fCount : F.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have fNE : F.Nonempty := ⟨∅, fAlg.empty_mem⟩
  obtain ⟨U, hU⟩ := fCount.exists_eq_range fNE
  have mU (i : ℕ) : MeasurableSet (U i) := by
    exact fGen.ge _ (measurableSet_generateFrom (hU.symm ▸ mem_range_self i))
  let bad (i : ℕ) : Set (Fin s → X) := {S | C * σ (U i) + Δ < A.law S (U i)}
  have mb (i : ℕ) : MeasurableSet (bad i) := measurableSet_lt measurable_const (law_measureable A _ (mU i))
  let W := disjointed bad
  let B : Set (Fin s → X) := ⋃ i, bad i
  have mB : MeasurableSet B := MeasurableSet.iUnion mb
  have hWB : (⋃ i, W i) = B := iUnion_disjointed
  have mW (i : ℕ) : MeasurableSet (W i) := MeasurableSet.disjointed mb i
  have dW : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed _
  let E (i : ℕ) : Set ((Fin s → X) × Y) := W i ×ˢ U i
  have mE (i : ℕ) : MeasurableSet (E i) := (mW i).prod (mU i)
  have dE : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (dW hij) hzi.1 hzj.1
  let Q : Set ((Fin s → X) × Y) := ⋃ i, E i
  have mQ : MeasurableSet Q := MeasurableSet.iUnion mE
  have onSet (i : ℕ) :
      C * productLaw A D (E i) + Δ * μ (W i) ≤ jointLaw A D (E i) := by
    change C * (μ.prod σ) (W i ×ˢ U i) + Δ * μ (W i) ≤ _
    rw [Measure.prod_prod, mul_comm (μ (W i)) (σ (U i)), ← mul_assoc, ← add_mul,
      joint_rectangle A D _ _ (mW i) (mU i), ← setLIntegral_const]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' (mW i)]
    exact Filter.Eventually.of_forall fun S hS => le_of_lt (show C * σ (U i) + Δ < A.law S (U i) from disjointed_subset bad i hS)
  have hs := ENNReal.tsum_le_tsum onSet
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← measure_iUnion dE mE, ← measure_iUnion dE mE, ← measure_iUnion dW mW, hWB] at hs
  have hc : C * productLaw A D Q ≠ ∞ := by
    haveI : IsProbabilityMeasure (productLaw A D) := by change IsProbabilityMeasure (μ.prod σ); infer_instance
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hb : Δ * μ B ≤ ENNReal.ofReal β :=
    ENNReal.le_of_add_le_add_left hc (hs.trans (H Q mQ))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal hβ] at hr
  have hB : μ.real B ≤ d := by
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_left hbad hd
    change d * (μ B).toReal ≤ β at hr
    change d * d < d * (μ B).toReal at hh
    nlinarith only [hh, hd2, hr]
  refine ⟨σ, inferInstance, Bᶜ, mB.compl, ?_, ?_⟩
  · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    change 1-d ≤ μ.real Bᶜ
    rw [measureReal_compl mB, probReal_univ]
    linarith
  · intro S hS O hO
    have hgood (i : ℕ) : A.law S (U i) ≤ C * σ (U i) + Δ := by
      by_contra! h
      exact hS (mem_iUnion.mpr ⟨i, h⟩)
    letI : IsProbabilityMeasure (A.law S) := by
      unfold RandAlg.law
      have hm : Measurable (A.run S) := A.measurable_run.comp (measurable_const.prodMk measurable_id)
      exact Measure.isProbabilityMeasure_map hm.aemeasurable
    have ht (B₀ : Set Y) : C * σ B₀ + Δ ≠ ∞ := by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩
    have conv (B₀ : Set Y) :
        (A.law S B₀ ≤ C * σ B₀ + Δ) ↔ (A.law S).real B₀ ≤ Real.exp k * σ.real B₀ + d := by
      rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ht B₀)]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul]
      simp only [C, Δ, ENNReal.toReal_ofReal (Real.exp_pos k).le, ENNReal.toReal_ofReal hd.le]
      rfl
    apply (conv O).mpr
    apply extend_from_algebra F fAlg fGen (A.law S) σ (Real.exp_pos k).le _ O hO
    intro A₀ hA₀
    rw [hU] at hA₀
    obtain ⟨i, rfl⟩ := hA₀
    exact (conv (U i)).mp (hgood i)

#print axioms application_bound
theorem solution (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (m : ℕ) (k β : ℝ)
    (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β < 1) (A : RandAlg X Y m) (D : ProbabilityMeasure X)
    (h : MaxInfoLE A D β k) :
    IsOWPGAt A D (Real.sqrt (β / (1 - (2 : ℝ) ^ (-k)))) (2 * k)
      (Real.sqrt (β / (1 - (2 : ℝ) ^ (-k)))) := by
  let d := Real.sqrt (β / (1 - (2 : ℝ) ^ (-k)))
  have ht : (2 : ℝ) ^ (-k) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : 0 ≤ (2 : ℝ) ^ (-k) := Real.rpow_nonneg (by norm_num) _
  have hden : 0 < 1 - (2 : ℝ) ^ (-k) := sub_pos.mpr ht
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hβ0 hden)
  have hd2 : β ≤ d ^ 2 := by
    change β ≤ Real.sqrt (β / (1 - (2 : ℝ) ^ (-k))) ^ 2
    rw [Real.sq_sqrt (div_nonneg hβ0.le hden.le), le_div_iff₀ hden]
    nlinarith only [mul_nonneg hβ0.le hn]
  obtain ⟨Sim, simProb, G, gm, gb, good⟩ := application_bound A D β k d hβ0.le hd hd2 h
  refine ⟨Sim, simProb, G, gm, gb, ?_⟩
  intro S hS O hO
  have H := good S hS O hO
  apply H.trans
  gcongr
  linarith

#print axioms solution

