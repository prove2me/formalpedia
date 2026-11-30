-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.inv_formalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:14:23.221144+00:00
-- url     : https://prove2.me/submissions/fde047b9-aa48-44c9-a5b4-f04b0a6e399d

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Theorems.hex_04.hex_6c.Thm_GroundTheory_Arith_Abelian_constantCoeff_invSeries
import Theorems.hex_40.hex_57.Thm_GroundTheory_Arith_Abelian_subst_X_invSeries
import Theorems.hex_e9.hex_1e.Thm_GroundTheory_LocalField_FormalGroup_eq_inv_of_subst_eq_zero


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
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : GroundTheory.LocalField.FormalGroup.inv (formalGroup W) = invSeries W :=
  (GroundTheory.LocalField.FormalGroup.eq_inv_of_subst_eq_zero _ (constantCoeff_invSeries W)
    (subst_X_invSeries W)).symm
end GroundTheory.Arith.Abelian
