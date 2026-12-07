-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.MaxIdealPoint.val_homApply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:22.302034+00:00
-- url     : https://prove2.me/submissions/4ff71005-1922-4a92-89f7-a7ea0ba9c163

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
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
theorem solution (f : Hom F G) (x : MaxIdealPoint F) :
    (homApply f x).val = psEvalAt (f.toPowerSeries : MvPowerSeries Unit 𝒪) fun _ => x.val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
