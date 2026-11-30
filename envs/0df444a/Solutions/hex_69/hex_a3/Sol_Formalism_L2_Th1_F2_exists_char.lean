-- Prove2me | solution 1 for Formalism.L2.Th1.F2.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:20.270134+00:00
-- url     : https://prove2.me/submissions/b21ee7da-fe39-4ed3-94bd-fbab584a48d5

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
import Theorems.hex_db.hex_82.Thm_Formalism_L2_Th1_F2_char_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (L : PeriodPair) (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ ω₀ ∈ L.lattice, F.thetaZeroCharacter L ω₀ L.ω₁ = a ∧ F.thetaZeroCharacter L ω₀ L.ω₂ = b := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, -(-1 : ℂ) ^ n = a := by
    rcases ha with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, -(-1 : ℂ) ^ m = b := by
    rcases hb with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  refine ⟨(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [(char_basis L m n).1, hn]
  · rw [(char_basis L m n).2, hm]
end Formalism.L2.Th1.F2
