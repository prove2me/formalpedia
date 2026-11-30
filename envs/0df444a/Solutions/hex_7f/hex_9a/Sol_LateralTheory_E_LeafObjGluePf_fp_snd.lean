-- Prove2me | solution 1 for LateralTheory.E.LeafObjGluePf.fp_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:10.918838+00:00
-- url     : https://prove2.me/submissions/d30c68a5-3694-4277-a8ef-9a4203c073a4

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjGluePf
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]
namespace LateralTheory.E.LeafObjGluePf
theorem _root_.solution {X Y Z : Scheme.{0}} (q : X ⟶ Z) (g : Y ⟶ Z) (hq : FP q) : FP (pullback.snd q g) := by
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end LateralTheory.E.LeafObjGluePf
