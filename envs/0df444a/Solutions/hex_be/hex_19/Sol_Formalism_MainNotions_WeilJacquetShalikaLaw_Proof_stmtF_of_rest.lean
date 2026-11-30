-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmtF_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:45:41.579049+00:00
-- url     : https://prove2.me/submissions/f4fb349e-3f81-4bf3-9c07-ec513810a594

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Theorems.hex_fa.hex_2a.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_stmt_of_rest
import Theorems.hex_a9.hex_d4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_stmt_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
variable {D : D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (hR : RestComp) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : KudlaFamilyStatement Fm :=
  ⟨0, fun _ _ _ _ => stmt_of_rest hR _ _ _ _ _ _ _⟩
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
