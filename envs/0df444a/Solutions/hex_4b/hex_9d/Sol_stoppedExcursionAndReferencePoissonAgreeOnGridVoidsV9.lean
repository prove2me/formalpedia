-- Prove2me | solution 1 for stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:16:39.124757+00:00
-- url     : https://prove2.me/submissions/86cfd96a-8ecf-47a4-bd6d-acd978d4e88c

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_19.hex_0d.Thm_stoppedExcursionEqualGridJointVoidFactorizationV9
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem localTimeLebesgueMassOfShiftedWindowV9 (s d : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Ioc s (s+d)) = (d : ENNReal) := by
  have hh : Real.toNNReal ⁻¹' Ioc s (s+d) ∩ Ici (0 : ℝ) = Ioc (s : ℝ) ((s:ℝ)+d) := by
    ext x
    change (s < x.toNNReal ∧ x.toNNReal ≤ s+d) ∧ 0 ≤ x ↔
      (s : ℝ) < x ∧ x ≤ (s:ℝ)+d
    rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe,NNReal.coe_add]
    exact ⟨fun h => h.1,fun h => ⟨h, (NNReal.coe_nonneg s).trans h.1.le⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),hh,Real.volume_Ioc]
  rw [add_sub_cancel_left,ENNReal.ofReal_coe_nnreal]
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem abstractPoissonFiniteDisjointVoidLawV9
    {Ω E I : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Measure E) (N : Ω → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (S : Finset I) (A : I → Set E) (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hd : (↑S : Set I).PairwiseDisjoint A)
    (hf : ∀ i ∈ S, m (A i) ≠ ⊤) :
    P {w | ∀ i ∈ S, N w (A i) = 0} =
      ∏ i ∈ S, ENNReal.ofReal (Real.exp (-(m (A i)).toReal)) := by
  classical
  let U := ⋃ i ∈ S, A i
  have hU : MeasurableSet U := by
    have he : U = ⋃ i : S, A i.val := by
      ext x
      simp only [U,Set.mem_iUnion,Subtype.exists]
    rw [he]
    exact MeasurableSet.iUnion (fun i => hA i.val i.property)
  have hMass : m U = ∑ i ∈ S, m (A i) := measure_biUnion_finset hd hA
  have hFin : m U < ⊤ := by
    rw [hMass]
    exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hf)
  have hK : Measurable (fun w => N w U) := hN.1.1 U hU
  have hLaw := hN.1.2.2.1 U hU hFin
  have h := congrArg (fun μ : Measure ENNReal => μ {0}) hLaw
  change (Measure.map (fun w => N w U) P) {0} =
      (Measure.map (Nat.cast : Nat → ENNReal) (poissonMeasure (m U).toNNReal)) {0} at h
  rw [Measure.map_apply hK (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h
  have heZ : (Nat.cast : Nat → ENNReal) ⁻¹' {0} = {0} := by ext k; simp
  rw [heZ,poissonMeasure_singleton] at h
  have he : (fun w => N w U) ⁻¹' {0} = {w | ∀ i ∈ S, N w (A i) = 0} := by
    ext w
    change N w U = 0 ↔ ∀ i ∈ S, N w (A i) = 0
    exact measure_biUnion_null_iff S.countable_toSet
  rw [he] at h
  rw [h]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,
    ]
  change ENNReal.ofReal (Real.exp (-(m U).toReal)) = _
  rw [hMass,ENNReal.toReal_sum hf, ← Finset.sum_neg_distrib,Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _)
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (d : NNReal) (B : Nat → Set ExcursionMarkV2)
    (hB : ∀ i, MeasurableSet (B i)) (hν : ∀ i, ν (B i) ≠ ⊤) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ i, Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ B i} = 0} =
      ENNReal.ofReal (Real.exp (-(ν (B i)).toReal*(d:ℝ)))) →
    ∀ n : Nat,
      Q ((n:NNReal)*d) {w | ∀ i ∈ Finset.range n,
        config w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} =
      P' {w | ∀ i ∈ Finset.range n,
        config' w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} := by
  dsimp only
  intro hVoid n
  let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
  let m := τ.prod ν
  let Z (i : Nat) := Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i
  have hm (i : Nat) : MeasurableSet (Z i) := measurableSet_Ioc.prod (hB i)
  have hDisj (i j : Nat) (hij : i < j) : Disjoint (Z i) (Z j) := by
    rw [Set.disjoint_left]
    intro a hi hj
    have h : a.1 ≤ ((j:NNReal)*d) := hi.1.2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hij)) (by positivity))
    exact h.not_gt hj.1.1
  have hd : (↑(Finset.range n) : Set Nat).PairwiseDisjoint Z := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hDisj i j h
    · exact (hDisj j i h).symm
  have hMass (i : Nat) : m (Z i) = (d : ENNReal) * ν (B i) := by
    unfold m Z
    rw [Measure.prod_prod,show (((i+1:Nat):NNReal)*d) = ((i:NNReal)*d)+d by
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul],localTimeLebesgueMassOfShiftedWindowV9]
  have hFinite (i : Nat) (_ : i ∈ Finset.range n) : m (Z i) ≠ ⊤ := by
    rw [hMass]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hν i)
  have hPoisson := abstractPoissonFiniteDisjointVoidLawV9 P' m config' hPRM
    (Finset.range n) Z (fun i _ => hm i) hd hFinite
  rw [stoppedExcursionEqualGridJointVoidFactorizationV9 P life term config hLife hConfig q hSurv hReg d B hB n]
  rw [hPoisson]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hVoid i,hMass,ENNReal.toReal_mul,ENNReal.coe_toReal]
  congr 2
  ring
