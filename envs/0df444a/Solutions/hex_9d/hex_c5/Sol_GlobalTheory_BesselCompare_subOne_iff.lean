-- Prove2me | solution 1 for GlobalTheory.BesselCompare.subOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:20.774289+00:00
-- url     : https://prove2.me/submissions/d831802e-9e6d-4415-ae97-30a7aa80a665

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_93.hex_74.Thm_GlobalTheory_BesselCompare_eMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) (n : GA D B) (v : B.V) (a : Fin ρ → AE D) :
    (subOne B n).mulVec (ratV (co B v)) = ((eMat B e).map (incA D)).mulVec a ↔
      actV B n v = vecA B v + ∑ l, a l • vecA B (e l) := by
  rw [eMat_mulVec]
  unfold subOne
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add']
  rfl
end GlobalTheory.BesselCompare
