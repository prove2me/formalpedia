-- Prove2me | solution 1 for LateralTheory.E.RelNormPf.app_res_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:08.554344+00:00
-- url     : https://prove2.me/submissions/e584513c-cf9d-4aa2-a0a6-f4690f5eb8e8

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf
namespace LateralTheory.E.RelNormPf
theorem _root_.solution {X T : Scheme.{0}} (c : X ⟶ T) {W V : T.Opens} (h : W ⟶ V) (a : Γ(T, V)) :
    c.app W (T.presheaf.map h.op a) =
      X.presheaf.map (homOfLE (c.preimage_mono h.le)).op (c.app V a) := by
  rw [← CommRingCat.comp_apply, c.naturality, CommRingCat.comp_apply]; rfl
end LateralTheory.E.RelNormPf
