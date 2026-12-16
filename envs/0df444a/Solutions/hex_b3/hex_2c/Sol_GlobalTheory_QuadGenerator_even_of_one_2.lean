-- Prove2me | solution 2 for GlobalTheory.QuadGenerator.even_of_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:28:15.254538+00:00
-- url     : https://prove2.me/submissions/9c99ddaf-937b-4d4d-b779-ec41669334a7

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_c6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntOfIsIntegral
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal UpperHalfPlane ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.QuadGenerator
theorem _root_.solution {d : ℕ} (h4 : d % 4 = 1) {t k n : ℤ} (h : t ^ 2 + d * k ^ 2 = 4 * n) : 2 ∣ t ∧ 2 ∣ k := by
  have sq : ∀ x : ℤ, x ^ 2 % 4 = 0 ∧ 2 ∣ x ∨ x ^ 2 % 4 = 1 ∧ ¬ 2 ∣ x := by
    intro x
    rcases Int.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; refine ⟨?_, ⟨r, by ring⟩⟩
      have : (r + r) ^ 2 = 4 * (r * r) := by ring
      rw [this]; simp
    · right; refine ⟨?_, by omega⟩
      have : (2 * r + 1) ^ 2 = 4 * (r * r + r) + 1 := by ring
      rw [this]; omega
  have hd : (d : ℤ) % 4 = 1 := by omega
  have hm : ((d : ℤ) * k ^ 2) % 4 = ((d : ℤ) % 4) * (k ^ 2 % 4) % 4 := Int.mul_emod _ _ _
  generalize (d : ℤ) * k ^ 2 = D at h hm
  rcases sq t with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;> rcases sq k with ⟨hk, hk'⟩ | ⟨hk, hk'⟩
  · exact ⟨ht', hk'⟩
  all_goals (exfalso; rw [hd, hk] at hm; omega)
