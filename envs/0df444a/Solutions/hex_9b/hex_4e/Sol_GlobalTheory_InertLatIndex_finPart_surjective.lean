-- Prove2me | solution 1 for GlobalTheory.InertLatIndex.finPart_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:44.086947+00:00
-- url     : https://prove2.me/submissions/168a76d6-7e7d-4138-b47a-0d484d81bdd4

import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexTransferAlongProjection
import Definitions.hex_0b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeIndexEqLocalUnitaryIndexAtInert
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.InertLatIndex
open GlobalTheory.InertLoc Formalism.UG
namespace GlobalTheory.InertLatIndex
theorem _root_.solution (D : D7) : Function.Surjective (finPart D) := by
  intro b
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.map_surjective (sndA D.host.F) (AlgHom.id D.host.F D.host.E)
    (fun b => ⟨pairA D.host.F 0 b, rfl⟩) Function.surjective_id b
  exact ⟨a, ha⟩
end GlobalTheory.InertLatIndex
