-- Prove2me | solution 1 for LateralTheory.E.E4.subsingleton_of_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:15.967741+00:00
-- url     : https://prove2.me/submissions/7fdd1564-d2fb-4171-b649-90b5d30fa9e1

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
import Theorems.hex_e1.hex_bd.Thm_LateralTheory_E_E4_eq_generic_of_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (hd : topologicalKrullDim X ≤ 0) : Subsingleton X :=
  ⟨fun x y => (eq_generic_of_dim hd x).trans (eq_generic_of_dim hd y).symm⟩
end LateralTheory.E.E4
