-- Prove2me | solution 1 for stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:16:46.441665+00:00
-- url     : https://prove2.me/submissions/0a68514d-515d-4850-a900-3cc61d285eaf

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_04.hex_2f.Thm_finiteOccupancyLawDeterminedByJointVoidsV9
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

private theorem stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9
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
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem cellMarkOccupanciesAgreeFromUnionVoidTestsV9
    {Ω Ω' T E I J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace T] [MeasurableSpace E] [Finite I] [Finite J]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → Measure (T × E)) (N' : Ω' → Measure (T × E))
    (hN : Measurable N) (hN' : Measurable N')
    (cell : I → Set T) (hCell : ∀ i, MeasurableSet (cell i))
    (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hAgree : ∀ S : Finset (I × J),
      let marks (i : I) := ⋃ j ∈ {j : J | (i,j) ∈ S}, B j
      P {w | ∀ i, N w (cell i ×ˢ marks i) = 0} =
      Q {w | ∀ i, N' w (cell i ×ˢ marks i) = 0}) :
    Measure.map (fun w (a : I × J) => decide (N w (cell a.1 ×ˢ B a.2) ≠ 0)) P =
      Measure.map (fun w (a : I × J) => decide (N' w (cell a.1 ×ˢ B a.2) ≠ 0)) Q := by
  classical
  let occ {W : Type} (F : W → Measure (T × E)) (w : W) (a : I × J) :=
    decide (F w (cell a.1 ×ˢ B a.2) ≠ 0)
  have hMeas {W : Type} [MeasurableSpace W] (F : W → Measure (T × E)) (hF : Measurable F) :
      Measurable (occ F) := by
    apply measurable_pi_lambda
    intro a
    have hm : MeasurableSet {w | F w (cell a.1 ×ˢ B a.2) = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe ((hCell a.1).prod (hB a.2))).comp hF) measurable_const
    apply measurable_to_countable'
    intro b
    cases b
    · have he : (fun w => occ F w a) ⁻¹' {false} = {w | F w (cell a.1 ×ˢ B a.2) = 0} := by
        ext w
        simp [occ]
      rw [he]
      exact hm
    · have he : (fun w => occ F w a) ⁻¹' {true} = {w | F w (cell a.1 ×ˢ B a.2) = 0}ᶜ := by
        ext w
        simp [occ]
      rw [he]
      exact hm.compl
  change Measure.map (occ N) P = Measure.map (occ N') Q
  apply finiteOccupancyLawDeterminedByJointVoidsV9 P Q (occ N) (occ N') (hMeas N hN) (hMeas N' hN')
  intro S
  have hEq {W : Type} (F : W → Measure (T × E)) :
      {w | ∀ a ∈ S, occ F w a = false} =
      {w | ∀ i, F w (cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j)) = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq,occ,decide_eq_false_iff_not,not_ne_iff]
    have hUnion (i : I) : cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j) =
        ⋃ j ∈ {j : J | (i,j) ∈ S}, cell i ×ˢ B j := by
      ext a
      simp only [Set.mem_prod,Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ht,j,hj,hb⟩
        exact ⟨j,hj,ht,hb⟩
      · rintro ⟨j,hj,ht,hb⟩
        exact ⟨ht,j,hj,hb⟩
    constructor
    · intro h i
      change F w (cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j)) = 0
      rw [hUnion,measure_biUnion_null_iff (Set.to_countable _)]
      exact fun j hj => h (i,j) hj
    · intro h a ha
      have hi : F w (cell a.1 ×ˢ (⋃ j ∈ {j : J | (a.1,j) ∈ S}, B j)) = 0 := h a.1
      rw [hUnion,measure_biUnion_null_iff (Set.to_countable _)] at hi
      exact hi a.2 ha
  rw [hEq N,hEq N']
  exact hAgree S
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite J]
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
    (d : NNReal) (n : Nat) (B : J → Set ExcursionMarkV2)
    (hB : ∀ j, MeasurableSet (B j))
    (D : Set ExcursionMarkV2) (hBD : ∀ j, B j ⊆ D) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    let cell (i : Fin n) := Ioc ((i.val:NNReal)*d) (((i.val+1:Nat):NNReal)*d)
    (∀ U : Set ExcursionMarkV2, MeasurableSet U → U ⊆ D →
      ν U ≠ ⊤ ∧ Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(d:ℝ)))) →
    Measure.map (fun w (a : Fin n × J) => decide (config w (cell a.1 ×ˢ B a.2) ≠ 0))
        (Q ((n:NNReal)*d)) =
      Measure.map (fun w (a : Fin n × J) => decide (config' w (cell a.1 ×ˢ B a.2) ≠ 0)) P' := by
  classical
  dsimp only
  intro hV
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let cell (i : Fin n) := Ioc ((i.val:NNReal)*d) (((i.val+1:Nat):NNReal)*d)
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  letI := hQ ((n:NNReal)*d)
  have hConfig' : Measurable config' :=
    Measure.measurable_of_measurable_coe _ hPRM.1.1
  apply cellMarkOccupanciesAgreeFromUnionVoidTestsV9 (Q ((n:NNReal)*d)) P'
    config config' hConfig hConfig' cell (fun _ => measurableSet_Ioc) B hB
  intro S
  dsimp only
  let marks (i : Fin n) := ⋃ j ∈ {j : J | (i,j) ∈ S}, B j
  let U (i : Nat) := if h : i < n then marks ⟨i,h⟩ else ∅
  have hU (i : Nat) : MeasurableSet (U i) := by
    by_cases h : i < n
    · simp only [U,dif_pos h,marks]
      exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hB j))
    · simp only [U,dif_neg h,MeasurableSet.empty]
  have hSub (i : Nat) : U i ⊆ D := by
    by_cases h : i < n
    · simp only [U,dif_pos h,marks]
      intro b hb
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      obtain ⟨_,h⟩ := Set.mem_iUnion.mp hj
      exact hBD j h
    · simp [U,h]
  have hu (i : Fin n) : U i.val = marks i := by
    simp only [U,dif_pos i.isLt]
  have hEq {W : Type} (F : W → Measure E) :
      {w | ∀ i : Fin n, F w (cell i ×ˢ marks i) = 0} =
      {w | ∀ i ∈ Finset.range n,
        F w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ U i) = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h i hi
      have hi' := Finset.mem_range.mp hi
      exact (hu ⟨i,hi'⟩).symm ▸ h ⟨i,hi'⟩
    · intro h i
      have hh := h i.val (Finset.mem_range.mpr i.isLt)
      change F w (cell i ×ˢ U i.val) = 0 at hh
      rwa [hu] at hh
  change Q ((n:NNReal)*d) {w | ∀ i : Fin n, config w (cell i ×ˢ marks i) = 0} =
    P' {w | ∀ i : Fin n, config' w (cell i ×ˢ marks i) = 0}
  rw [hEq config,hEq config']
  exact stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9 P P' life term config hLife hConfig
    q hSurv hReg ν config' hPRM d U hU (fun i => (hV _ (hU i) (hSub i)).1)
    (fun i => (hV _ (hU i) (hSub i)).2) n
