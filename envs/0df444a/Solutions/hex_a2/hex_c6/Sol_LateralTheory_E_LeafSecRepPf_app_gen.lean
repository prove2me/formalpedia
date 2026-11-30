-- Prove2me | solution 1 for LateralTheory.E.LeafSecRepPf.app_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:01.72902+00:00
-- url     : https://prove2.me/submissions/75b6c8c2-9644-49f4-bb15-d7bf01e4991a

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_c5.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecRepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecRepPf
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
universe u
variable {C : Type u} [Category.{0} C] (R : Type 1) [Ring R]
namespace LateralTheory.E.LeafSecRepPf
theorem _root_.solution {U U' V : C} (a : V ⟶ U') (b : U' ⟶ U) :
    ((FP R).map b).app (op V) (gen R a) = gen R (a ≫ b) :=
  ModuleCat.free_map_apply (R := R) _ _
end LateralTheory.E.LeafSecRepPf
