-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:15:36.426077+00:00
-- url     : https://prove2.me/submissions/810f957f-bfaf-4bdf-bc50-172dd290b922

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_00.hex_d1.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_eq_evalPoint
import Theorems.hex_6c.hex_5d.Thm_GroundTheory_LocalField_FormalGroup_Hom_intCast_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
open GroundTheory.Arith.Abelian.MaxIdealPoint
variable {F G H : FormalGroup 𝒪}
namespace GroundTheory.Arith.Abelian.MaxIdealPoint
theorem _root_.solution [F.IsComm] (n : ℤ) (x : MaxIdealPoint F) :
    homApply (n : Hom F F) x = n • x := by
  rw [homApply_eq_evalPoint, Hom.intCast_apply]
  change evalPointHom (fun _ : Unit => x) (n • pointVar ()) = _
  rw [map_zsmul]
  change n • evalPoint (fun _ : Unit => x) (pointVar ()) = _
  rw [evalPoint_pointVar]
end GroundTheory.Arith.Abelian.MaxIdealPoint
