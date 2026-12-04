-- Prove2me | solution 1 for nonnegativeGenuineLadderSelectedOvershootKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:17:09.550398+00:00
-- url     : https://prove2.me/submissions/26acadf3-9412-4939-8d8f-b98364040418

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_76.hex_01.Thm_Kyprianou_Ch05_exercise54CorrelatedBivariateQuadrupleLawV2
import Theorems.hex_56.hex_cb.Thm_bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Topology.Order.LeftRightLim

open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open Filter Set MeasureTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal Topology

private theorem realAndNonnegativeTimeRectangleMarginalsAgreeV1
    (U : Measure (NNReal × ℝ)) (Mu : Measure (ℝ × ℝ))
    (hSupp : Mu ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)))ᶜ = 0)
    (At As : Set NNReal) (hAt : MeasurableSet At) (hAs : MeasurableSet As) :
    let c (u : NNReal × ℝ) : ℝ × ℝ := ((u.1:ℝ),u.2)
    let d (u : ℝ × ℝ) : NNReal × ℝ := (u.1.toNNReal,u.2)
    let T := (fun z : NNReal => (z:ℝ)) '' At
    let S := (fun z : NNReal => (z:ℝ)) '' As
    MeasurableSet T ∧ MeasurableSet S ∧
      ((U.map c).restrict (Prod.fst ⁻¹' S)).map Prod.snd =
        (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd ∧
      (∀ B : Set ℝ, MeasurableSet B → ((Mu.restrict (Prod.fst ⁻¹' T)).map Prod.snd) B =
        (Mu.map d) {p | p.1 ∈ At ∧ p.2 ∈ B}) := by
  classical
  dsimp only
  let c (u : NNReal × ℝ) : ℝ × ℝ := ((u.1:ℝ),u.2)
  let d (u : ℝ × ℝ) : NNReal × ℝ := (u.1.toNNReal,u.2)
  let T := (fun z : NNReal => (z:ℝ)) '' At
  let S := (fun z : NNReal => (z:ℝ)) '' As
  have hc : Measurable c := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hd : Measurable d := (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hImage (A : Set NNReal) : (fun z : NNReal => (z:ℝ)) '' A =
      {z : ℝ | 0 ≤ z ∧ z.toNNReal ∈ A} := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨NNReal.zero_le_coe,by simpa⟩
    · rintro ⟨hz,hm⟩
      exact ⟨z.toNNReal,hm,Real.coe_toNNReal _ hz⟩
  have hMeas (A : Set NNReal) (hA : MeasurableSet A) :
      MeasurableSet ((fun z : NNReal => (z:ℝ)) '' A) := by
    rw [hImage]
    exact measurableSet_Ici.inter (hA.preimage continuous_real_toNNReal.measurable)
  have hT := hMeas At hAt
  have hS := hMeas As hAs
  refine ⟨hT,hS,?_,?_⟩
  · ext B hB
    have hSB := hS.preimage (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hAS := hAs.preimage (measurable_fst : Measurable (Prod.fst : NNReal × ℝ → NNReal))
    rw [Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd),
      Measure.map_apply hc ((hB.preimage measurable_snd).inter hSB),
      Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd)]
    congr 1
    ext z
    simp [c,S,hImage,NNReal.zero_le_coe]
  · intro B hB
    let J : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ p.2 ∈ B}
    have hJ : MeasurableSet J := (hAt.preimage measurable_fst).inter (hB.preimage measurable_snd)
    rw [Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd),Measure.map_apply hd hJ]
    apply measure_congr
    have hGood : ∀ᵐ z ∂Mu, z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ae_iff.mpr hSupp
    filter_upwards [hGood] with z hz
    change (z.2 ∈ B ∧ z.1 ∈ T) = (z.1.toNNReal ∈ At ∧ z.2 ∈ B)
    have hx : 0 ≤ z.1 := hz.1
    simp [T,hImage,hx,and_comm]

private theorem genuineLadderSelectedPositiveOvershootHasCommonRenewalKernelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Ω → ℝ) (E : Ω → WithTop NNReal)
    (eta dX dY : ℝ) (Pi : Measure (ℝ × ℝ)) (U : Measure (NNReal × ℝ))
    (hBiv : IsKilledBivariateSubordinator P X Y E eta dX dY Pi)
    (hStat : ∀ s t : NNReal,
      P.map (fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w)) =
        P.map (fun w => (X t w,Y t w)))
    (hInd : ∀ (n : ℕ) (times : Fin (n+1) → NNReal), Monotone times →
      iIndepFun (fun i : Fin n => fun w =>
        (X (times i.succ) w-X (times i.castSucc) w,
          Y (times i.succ) w-Y (times i.castSucc) w)) P)
    (hNoZero : Pi {((0:ℝ),(0:ℝ))} = 0)
    (hPot : IsBivariateKilledPotential P X Y E (U.map (fun u => ((u.1:ℝ),u.2))))
    (hLX : IsLeftLimitVersion P X Xleft) (hLY : IsLeftLimitVersion P Y Yleft)
    (At As : Set NNReal) (hAt : MeasurableSet At) (hAs : MeasurableSet As)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let toR (z : NNReal) : ℝ := z
    let nu := Pi.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    P {w | let t := passageFiniteTime Y E x w
      PassageFinite Y E x w ∧
      X t w-Xleft t w ∈ toR '' At ∧ Xleft t w ∈ toR '' As ∧
      x-Yleft t w ∈ Icc 0 x ∧ y < Y t w-x} =
    ∫⁻ g in Icc 0 x, nu {z | z.1 ∈ At ∧ y+x-g < z.2} ∂V := by
  dsimp only
  let c (z : NNReal × ℝ) : ℝ × ℝ := ((z.1:ℝ),z.2)
  let d (z : ℝ × ℝ) : NNReal × ℝ := (z.1.toNNReal,z.2)
  let T := (fun z : NNReal => (z:ℝ)) '' At
  let S := (fun z : NNReal => (z:ℝ)) '' As
  let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
  let UT := ((U.map c).restrict (Prod.fst ⁻¹' S)).map Prod.snd
  let VT := (Pi.restrict (Prod.fst ⁻¹' T)).map Prod.snd
  have h := hBiv
  obtain ⟨_,_,_,_,_,_,_,_,_,hSupp,_,_⟩ := h
  obtain ⟨hT,hS,hU,hTail⟩ := realAndNonnegativeTimeRectangleMarginalsAgreeV1
    U Pi hSupp At As hAt hAs
  have hTp : T ⊆ Ici (0:ℝ) := by rintro _ ⟨t,_,rfl⟩; exact NNReal.zero_le_coe
  have hSp : S ⊆ Ici (0:ℝ) := by rintro _ ⟨s,_,rfl⟩; exact NNReal.zero_le_coe
  have hQuad := Kyprianou.Ch05.exercise54CorrelatedBivariateQuadrupleLawV2
    P X Y Xleft Yleft E eta dX dY Pi (U.map c) hBiv hStat hInd hNoZero hPot hLX hLY
      x hx T S (Icc 0 x) (Ioi y) hT hS measurableSet_Icc measurableSet_Ioi
      hTp hSp (fun _ h => h) (fun _ h => hy.trans h)
  have hMarg := bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
    (U.map c) Pi x y hx.le hy T S hT hS
  change P {w | PassageFinite Y E x w ∧
    X (passageFiniteTime Y E x w) w-Xleft (passageFiniteTime Y E x w) w ∈ T ∧
    Xleft (passageFiniteTime Y E x w) w ∈ S ∧
    x-Yleft (passageFiniteTime Y E x w) w ∈ Icc 0 x ∧
    Y (passageFiniteTime Y E x w) w-x ∈ Ioi y} =
    ∫⁻ g in Icc 0 x, (Pi.map d) {z | z.1 ∈ At ∧ y+x-g < z.2} ∂V
  change bivariateQuadrupleKernel (U.map c) Pi x T S (Icc 0 x) (Ioi y) =
    ∫⁻ g in Icc 0 x, VT (Ioi (y+x-g)) ∂UT at hMarg
  rw [hQuad,hMarg,show UT = V from hU]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro g _
  exact hTail (Ioi (y+x-g)) measurableSet_Ioi

private theorem bivariateNonnegativeLadderHasCanonicalRealLeftVersionsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : IsBivariateSubordinator P Z) :
    let X (t : NNReal) (w : Ω) : ℝ := (Z t w).1
    let Y (t : NNReal) (w : Ω) : ℝ := (Z t w).2
    IsLeftLimitVersion P X (fun t w => Function.leftLim (fun s => X s w) t) ∧
    IsLeftLimitVersion P Y (fun t w => Function.leftLim (fun s => Y s w) t) := by
  dsimp only
  obtain ⟨_,_,hMono,_,_,_⟩ := hZ
  constructor
  · filter_upwards [hMono] with w hw
    have hX : Monotone (fun t => ((Z t w).1:ℝ)) := fun _ _ ht => by exact_mod_cast hw.1 ht
    exact fun t _ => hX.tendsto_leftLim t
  · filter_upwards [hMono] with w hw
    have hY : Monotone (fun t => ((Z t w).2:ℝ)) := fun _ _ ht => by exact_mod_cast hw.2 ht
    exact fun t _ => hY.tendsto_leftLim t

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (E : Ω → WithTop NNReal)
    (eta dT dH : ℝ) (ν : Measure (ℝ × ℝ)) (U : Measure (NNReal × ℝ))
    (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z)
    (hBiv : IsKilledBivariateSubordinator P (fun t w => ((Z t w).1:ℝ))
      (fun t w => ((Z t w).2:ℝ)) E eta dT dH ν)
    (hStat : ∀ s t : NNReal,
      P.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
        P.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) P)
    (hNoZero : ν {((0:ℝ),(0:ℝ))} = 0)
    (hPot : IsBivariateKilledPotential P (fun t w => ((Z t w).1:ℝ))
      (fun t w => ((Z t w).2:ℝ)) E (U.map (fun u => ((u.1:ℝ),u.2))))
    (At As : Set NNReal) (hAt : MeasurableSet At) (hAs : MeasurableSet As)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let f (t : NNReal) (w : Ω) : ℝ := (Z t w).1
    let g (t : NNReal) (w : Ω) : ℝ := (Z t w).2
    let fl (t : NNReal) (w : Ω) := Function.leftLim (fun r => f r w) t
    let gl (t : NNReal) (w : Ω) := Function.leftLim (fun r => g r w) t
    let toR (z : NNReal) : ℝ := z
    let nν := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    P {w | let t := passageFiniteTime g E x w
      PassageFinite g E x w ∧
      f t w-fl t w ∈ toR '' At ∧ fl t w ∈ toR '' As ∧
      x-gl t w ∈ Icc 0 x ∧ y < g t w-x} =
    ∫⁻ z in Icc 0 x, nν {v | v.1 ∈ At ∧ y+x-z < v.2} ∂V := by
  obtain ⟨hl,hr⟩ := bivariateNonnegativeLadderHasCanonicalRealLeftVersionsV1 P Z hZ
  exact genuineLadderSelectedPositiveOvershootHasCommonRenewalKernelV1 P _ _ _ _ E
    eta dT dH ν U hBiv hStat hInd hNoZero hPot hl hr At As hAt hAs x y hx hy
