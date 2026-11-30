-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.factor_iff_myTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:48:38.428375+00:00
-- url     : https://prove2.me/submissions/1647a49e-6537-4f84-ba4f-7b6abb2e9807

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_de.hex_87.Thm_GlobalTheory_MeasTupleEq_prod_localIndex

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
theorem _root_.solution {T : ThetaTied D X} {Z : DivX D} (hP : PlacesTied T Z) : MeasFactor T ↔ ThetaDivisorCompatibility X Z := by
  refine forall_congr' fun μ => ?_
  obtain ⟨e, he⟩ := hP μ
  constructor
  · rintro ⟨S, hS, hm⟩ j hj
    rw [hm j hj, prod_localIndex e he S hS]
  · intro h
    have hfin : (ramPlaces T μ).Finite := Set.finite_coe_iff.1 (Finite.of_equiv _ e)
    refine ⟨hfin.toFinset, hfin.coe_toFinset, fun j hj => ?_⟩
    rw [h j hj, prod_localIndex e he _ hfin.coe_toFinset]
end GlobalTheory.MeasTupleEq
