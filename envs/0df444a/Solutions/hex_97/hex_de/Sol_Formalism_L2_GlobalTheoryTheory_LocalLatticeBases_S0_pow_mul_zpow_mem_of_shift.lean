-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_mul_zpow_mem_of_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:56.416173+00:00
-- url     : https://prove2.me/submissions/036a245e-369f-4749-a6ce-31397e77e060

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (T : ℕ) (p : ℂ) (hpO : p ∈ O) (hTp : (T : ℂ) * p⁻¹ ∈ O) (n : ℕ) (s : ℤ)
    (hns : 0 ≤ (n : ℤ) + s) : (T : ℂ) ^ n * p ^ s ∈ O := by
  by_cases hs : 0 ≤ s
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s = m := ⟨s.toNat, (Int.toNat_of_nonneg hs).symm⟩
    rw [hm, zpow_natCast]
    exact O.mul_mem (O.pow_mem (natCast_mem O T) n) (O.pow_mem hpO m)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s = -(m : ℤ) := ⟨(-s).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    have hmn : m ≤ n := by omega
    rw [hm, zpow_neg, zpow_natCast, ← Nat.sub_add_cancel hmn, pow_add, mul_assoc, ← inv_pow, ← mul_pow]
    exact O.mul_mem (O.pow_mem (natCast_mem O T) _) (O.pow_mem hTp m)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
