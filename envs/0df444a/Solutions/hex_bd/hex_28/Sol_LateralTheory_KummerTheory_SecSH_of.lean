-- Prove2me | solution 1 for LateralTheory.KummerTheory.SecSH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:28.539495+00:00
-- url     : https://prove2.me/submissions/f0664507-b7c3-4aac-a233-1d91a0d6b1a7

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
import Theorems.hex_42.hex_45.Thm_LateralTheory_KummerTheory_SecSHPf_bij_of_top
import Theorems.hex_7a.hex_5f.Thm_LateralTheory_KummerTheory_SecSHPf_top_of_sect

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
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (h : SecSHPf.ShSect) : SecSH := by
  intro A _ hA R _ M
  exact SecSHPf.bij_of_top R M _ (SecSHPf.top_of_sect h A hA)
end LateralTheory.KummerTheory
