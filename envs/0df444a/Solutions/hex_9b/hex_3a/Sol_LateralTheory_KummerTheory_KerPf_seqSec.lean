-- Prove2me | solution 1 for LateralTheory.KummerTheory.KerPf.seqSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:46.639629+00:00
-- url     : https://prove2.me/submissions/22ebcfc3-6d21-4d0e-8cf2-95ce4b774c9e

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Theorems.hex_01.hex_43.Thm_P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer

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
universe u
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.KerPf
namespace LateralTheory.KummerTheory.KerPf
theorem _root_.solution (S : ℕ → Type u) [∀ a, Finite (S a)] [∀ a, Nonempty (S a)] (t : ∀ a, S (a + 1) → S a) :
    ∃ s : ∀ a, S a, ∀ a, t a (s (a + 1)) = s a :=
  _root_.P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7 S t
end LateralTheory.KummerTheory.KerPf
