-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.Ub_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:59.164936+00:00
-- url     : https://prove2.me/submissions/d15313e7-1a01-462b-9c35-2e3f71680669

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_a5.hex_b2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_mem_Ub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) {j j' : ℤ} (h : j ≤ j') :
    Ub Fil e j' ≤ Ub Fil e j := by
  intro c hc
  rw [mem_Ub] at hc ⊢
  exact fun i hi => hc i (lt_of_lt_of_le hi h)
end Formalism.MainNotions.N.Ln34.CrystallineExponents
