-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.myTied_not_measTupleTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:16:21.887062+00:00
-- url     : https://prove2.me/submissions/3a3bf279-80f3-4131-9dd0-f87aafb6ea47

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_2e.hex_a7.Thm_GlobalTheory_MeasTupleEq_mY_ne_one
import Theorems.hex_e5.hex_ed.Thm_GlobalTheory_MeasTuple_myTied_setMY
import Theorems.hex_d7.hex_97.Thm_GlobalTheory_MeasTuple_trivial_factor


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
theorem _root_.solution (T : ThetaTied D X) (Z : DivX D) {μ : D.what₂.Tup} (hμ : (ramPlaces T μ).Nonempty) :
    ∃ (X' : ThetaX D) (T' : ThetaTied D X') (Z' : DivX D), Z'.Qp = Z.Qp ∧ (∀ ν, ramPlaces T' ν = ramPlaces T ν) ∧
      (∀ ν j, X'.mY ν j = 1) ∧ ThetaDivisorCompatibility X' Z' ∧ ¬ PlacesTied T' Z' ∧ ¬ MeasFactor T' ∧
      ¬ MeasTupleTied T' Z' := by
  have hn : ¬ PlacesTied (GlobalTheory.MeasTuple.thetaDivisorRestriction T (GlobalTheory.MeasTuple.rep Z 0)) (GlobalTheory.MeasTuple.rep Z 0) := fun h => by
    obtain ⟨e, -⟩ := h μ
    obtain ⟨v, hv⟩ := hμ
    exact (e.symm ⟨v, hv⟩).1.elim0
  exact ⟨_, GlobalTheory.MeasTuple.thetaDivisorRestriction T (GlobalTheory.MeasTuple.rep Z 0), GlobalTheory.MeasTuple.rep Z 0, rfl, fun _ => rfl,
    (GlobalTheory.MeasTuple.trivial_factor X Z).2.2, GlobalTheory.MeasTuple.myTied_setMY _ _, hn,
    fun h => mY_ne_one h (μ := μ) hμ ((GlobalTheory.MeasTuple.trivial_factor X Z).2.2 μ 1), fun h => hn h.places⟩
end GlobalTheory.MeasTupleEq
