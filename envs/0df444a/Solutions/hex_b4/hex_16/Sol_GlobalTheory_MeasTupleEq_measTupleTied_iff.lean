-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.measTupleTied_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:19.705927+00:00
-- url     : https://prove2.me/submissions/28f24254-cd79-4e22-a47c-b0f8769cb3a4

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_a7.hex_26.Thm_GlobalTheory_MeasTupleEq_factor_iff_myTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
variable {D : D7} {X : ThetaX D}
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution (T : ThetaTied D X) (Z : DivX D) :
    MeasTupleTied T Z ↔ (∀ μ, ∀ v ∈ ramPlaces T μ, IsSplit D v) ∧ PlacesTied T Z ∧ ThetaDivisorCompatibility X Z :=
  ⟨fun h => ⟨h.split, h.places, (factor_iff_myTied h.places).1 h.factor⟩,
    fun h => ⟨h.1, h.2.1, (factor_iff_myTied h.2.1).2 h.2.2⟩⟩
end GlobalTheory.MeasTupleEq
