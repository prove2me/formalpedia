-- Prove2me | solution 1 for GlobalTheory.T.aestronglyMeasurable_besselFunction_continuousFamily
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:37:00.230155+00:00
-- url     : https://prove2.me/submissions/4f652663-bbc3-4a5b-a479-448a9a3c8ddf

import Mathlib
import Definitions.hex_04.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableBesselFunctionContinuousFami
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableBesselFunctionContinuousFamiStatement
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_besselJ_family_aestronglyMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (α : Type) [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] (μ : Measure α) [SFinite μ] (U : Set α) (γ : α → B.Mat k r) (V : Set (B.Mat k r)) (H : B.Mat k r → (Wq →L[ℂ] Wp)), IsOpen U → ContinuousOn γ U → (∀ x ∈ U, ∀ q, Bs.inSS q → B.sgs q (γ x) ∈ V) → ContinuousOn H V → AEStronglyMeasurable (fun x => B.JF Bs H (γ x)) (μ.restrict U) := by
  first | exact @GlobalTheory.besselJ_family_aestronglyMeasurable | exact GlobalTheory.besselJ_family_aestronglyMeasurable | (intros; apply GlobalTheory.besselJ_family_aestronglyMeasurable <;> assumption)
