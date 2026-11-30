-- Prove2me | solution 1 for LateralTheory.E.DescStepPf.bounds_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:18.781947+00:00
-- url     : https://prove2.me/submissions/bf8e6db5-f5a5-45dc-8b98-87061f97a91f

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_d9.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction_Bounds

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
open LateralTheory LateralTheory.E LateralTheory.E.DescStepPf
namespace LateralTheory.E.DescStepPf
theorem _root_.solution (R : Type) [CommRing R] (E : Spc) : ((chains R).obj E).IsStrictlyLE 0 := by
  show CochainComplex.IsStrictlyLE (((chainsN R).obj E).extend ComplexShape.embeddingDownNat) 0
  infer_instance
end LateralTheory.E.DescStepPf
