-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.lemmaNcGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:53:19.720216+00:00
-- url     : https://prove2.me/submissions/edaeb73e-46c6-420c-bec9-02cbe5e6b914

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Theorems.hex_b2.hex_ca.Thm_Formalism_L2_SG_LemmaN_exists_prime_over
import Theorems.hex_11.hex_f7.Thm_Formalism_L2_SG_LemmaN_lemmaNcGlob_of_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution : LemmaNcGlob := by
  intro E V _ _ _ _ _ _ _ L hL β hfin g₁ g₂ hg₁ hg₂ hne _ _ h₁ h₂
  obtain ⟨P₁, hP₁, hg₁P⟩ := exists_prime_over E hg₁
  obtain ⟨P₂, hP₂, hg₂P⟩ := exists_prime_over E hg₂
  exact lemmaNcGlob_of_exists E V L hL β hfin hg₁ hg₂ hne hP₁.ne_top hP₂.ne_top hg₁P hg₂P
    (h₁ P₁ hP₁ hg₁P) (h₂ P₂ hP₂ hg₂P)
end Formalism.L2.SG.LemmaN
