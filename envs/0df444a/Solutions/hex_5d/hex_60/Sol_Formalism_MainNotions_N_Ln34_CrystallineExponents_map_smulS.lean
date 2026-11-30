-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.map_smulS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:13:06.327337+00:00
-- url     : https://prove2.me/submissions/2c3063de-c5eb-45bb-80f6-5830ce0b6c57

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_5e.hex_48.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_smulS_eq_sum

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
theorem _root_.solution {E' : Type} [AddCommGroup E'] [Module LL E'] (π : E →ₗ[LL] E') {M : ℤ}
    {f : ℤ → E} (hf : LB M f) (g : PowerSeries LL) (j : ℤ) :
    π (smulS g f j) = smulS g (fun k => π (f k)) j := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, j - M < N := ⟨(j - M).toNat + 1, by omega⟩
  have hf' : LB M (fun k => π (f k)) := fun k hk => by
    simp only [hf k hk, map_zero]
  rw [smulS_eq_sum hf g j N hN, smulS_eq_sum hf' g j N hN, map_sum]
  simp only [map_smul]
end Formalism.MainNotions.N.Ln34.CrystallineExponents
