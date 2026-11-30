-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.exists_unit_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:17:34.92976+00:00
-- url     : https://prove2.me/submissions/151c0bca-33b3-4480-8c17-654d0ec29e1f

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_GoodCharsCompare_exists_dg_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_GoodCharsCompare_g_pow_sub_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {y : Fbar g} (hy : y ^ (g ^ 1 - 1) = 1) :
    ∃ c : (ZMod g)ˣ, algebraMap (ZMod g) (Fbar g) c = y := by
  obtain ⟨k, hk⟩ := exists_dg_mul one_pos hy
  have h1 : dg y = 1 := Nat.eq_one_of_mul_eq_one_right hk.symm
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [← hc, map_zero, zero_pow (g_pow_sub_pos one_pos).ne'] at hy
    exact zero_ne_one hy
  exact ⟨Units.mk0 c hc0, hc⟩
end GlobalTheory.GoodCharsCompare
