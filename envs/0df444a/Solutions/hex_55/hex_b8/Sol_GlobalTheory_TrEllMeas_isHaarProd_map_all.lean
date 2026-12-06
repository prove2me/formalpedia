-- Prove2me | solution 1 for GlobalTheory.TrEllMeas.isHaarProd_map_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:26.470067+00:00
-- url     : https://prove2.me/submissions/ec2f7313-9307-4c8b-9225-04e8f6b4e170

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEquivCentralizerWithMeasureStatement
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCentralizerMeasuresFromUnitaryTorus
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEllMeas
open GlobalTheory.RestrMeas
theorem solution {X X' W V : Type} {Ya Ya' : W → Type} {Yf Yf' : V → Type} [Fintype W]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [Group X'] [TopologicalSpace X'] [IsTopologicalGroup X'] [MeasurableSpace X'] [BorelSpace X']
    [∀ w, Group (Ya w)] [∀ w, TopologicalSpace (Ya w)] [∀ w, IsTopologicalGroup (Ya w)]
    [∀ w, MeasurableSpace (Ya w)] [∀ w, BorelSpace (Ya w)]
    [∀ w, Group (Ya' w)] [∀ w, TopologicalSpace (Ya' w)] [∀ w, IsTopologicalGroup (Ya' w)]
    [∀ w, MeasurableSpace (Ya' w)] [∀ w, BorelSpace (Ya' w)]
    [∀ v, Group (Yf v)] [∀ v, TopologicalSpace (Yf v)] [∀ v, IsTopologicalGroup (Yf v)]
    [∀ v, MeasurableSpace (Yf v)] [∀ v, BorelSpace (Yf v)]
    [∀ v, Group (Yf' v)] [∀ v, TopologicalSpace (Yf' v)] [∀ v, IsTopologicalGroup (Yf' v)]
    [∀ v, MeasurableSpace (Yf' v)] [∀ v, BorelSpace (Yf' v)]
    {pa : ∀ w, X →* Ya w} {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)}
    {pa' : ∀ w, X' →* Ya' w} {pf' : ∀ v, X' →* Yf' v} {K' : ∀ v, Subgroup (Yf' v)}
    {μa : ∀ w, Measure (Ya' w)} {μf : ∀ v, Measure (Yf' v)} {ν : Measure X'}
    (h : IsHaarProd pa' pf' K' μa μf ν) (e : X' ≃ₜ* X) (ea : ∀ w, Ya' w ≃ₜ* Ya w) (ef : ∀ v, Yf' v ≃ₜ* Yf v)
    (ha : ∀ w x, pa w (e x) = ea w (pa' w x)) (hf : ∀ v x, pf v (e x) = ef v (pf' v x))
    (hK : ∀ v, IsOpen (K v : Set (Yf v))) (hKK : ∀ᶠ v in cofinite, ∀ t, ef v t ∈ K v ↔ t ∈ K' v) :
    IsHaarProd pa pf K (fun w => (μa w).map (ea w)) (fun v => (μf v).map (ef v)) (ν.map e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ma : ∀ w s, (μa w).map (ea w) s = μa w (ea w ⁻¹' s) := fun w s =>
    (ea w).toHomeomorph.toMeasurableEquiv.map_apply s
  have mf : ∀ v s, (μf v).map (ef v) s = μf v (ef v ⁻¹' s) := fun v s =>
    (ef v).toHomeomorph.toMeasurableEquiv.map_apply s
  have m : ∀ s, ν.map e s = ν (e ⁻¹' s) := fun s => e.toHomeomorph.toMeasurableEquiv.map_apply s
  obtain ⟨S₀, hS⟩ := exists_finset_of_eventually (h4.1.and hKK)
  refine ⟨fun w => (ea w).isHaarMeasure_map _, fun v => (ef v).isHaarMeasure_map _, e.isHaarMeasure_map _,
    isCylProd_of_large (K := fun v => (K v : Set (Yf v))) (fun v => (hK v).measurableSet) S₀ (fun v hv => ?_)
      (fun _ _ => rfl) fun S hs A B hA hB => ?_⟩
  · rw [mf, ← (hS v hv).1]
    exact congrArg _ (Set.ext (hS v hv).2)
  · simp only [ma, mf, m]
    rw [← h4.2 S (fun v hv => (hS v fun h' => hv (hs h')).1) _ _
      (fun w => (map_continuous (ea w)).measurable (hA w)) fun v hv => (map_continuous (ef v)).measurable (hB v hv)]
    refine congrArg ν (Set.ext fun x => ?_)
    simp only [mem_preimage, mem_cyl, ha, hf]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun v hv =>
      (hS v fun h' => hv (hs h')).2 _
