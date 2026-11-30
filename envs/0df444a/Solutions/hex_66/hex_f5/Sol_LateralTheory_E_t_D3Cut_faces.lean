-- Prove2me | solution 1 for LateralTheory.E.t_D3Cut.faces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:52.728565+00:00
-- url     : https://prove2.me/submissions/c8a00658-d47f-4374-894a-a0f41b610493

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
import Theorems.hex_21.hex_b1.Thm_LateralTheory_E_t_D3Cut_nerve_zero
import Theorems.hex_15.hex_0c.Thm_LateralTheory_E_t_D3Cut_nerve_succ
import Theorems.hex_f4.hex_47.Thm_LateralTheory_E_t_D3Cut_face_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut
namespace LateralTheory.E.t_D3Cut
theorem _root_.solution : Faces := fun _ _ X _ g =>
  ⟨face_of X g _ _ (nerve_zero g), fun j => face_of X g _ _ (nerve_succ g j)⟩
end LateralTheory.E.t_D3Cut
