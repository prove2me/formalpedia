-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_int_of_finiteDiagonal_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:46.722116+00:00
-- url     : https://prove2.me/submissions/94b0dfa8-7402-4989-a467-925055eda585

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_1e.hex_9c.Thm_GroundTheory_Automorphic_GL2Classical_exists_int_of_mem_levelIdeal
import Theorems.hex_dd.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_exists_int_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {γ : GL (Fin 2) ℚ}
    (h : finiteDiagonal ℚ 2 γ ∈ Gamma0Level N) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, (A i j : ℚ) = γ i j) ∧ (N : ℤ) ∣ A 1 0 ∧
      (A.det = 1 ∨ A.det = -1) := by
  obtain ⟨A, hA⟩ := exists_int_entries N h
  obtain ⟨B, hB⟩ := exists_int_entries N (γ := γ⁻¹) (by rw [map_inv]; exact inv_mem h)
  refine ⟨A, hA, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_int_of_mem_levelIdeal N (x := γ 1 0) h.2
    refine ⟨m, ?_⟩
    have := hA 1 0
    rw [hm] at this
    exact_mod_cast this
  · have hAB : A * B = 1 := by
      have hmap : (Int.castRingHom ℚ).mapMatrix (A * B) = (Int.castRingHom ℚ).mapMatrix 1 := by
        rw [map_mul, map_one]
        have e1 : (Int.castRingHom ℚ).mapMatrix A = (γ : Matrix (Fin 2) (Fin 2) ℚ) := by
          ext i j; exact hA i j
        have e2 : (Int.castRingHom ℚ).mapMatrix B = ((γ⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
          ext i j; exact hB i j
        rw [e1, e2, Units.mul_inv]
      exact Matrix.ext fun i j => Int.cast_injective (α := ℚ)
        (show (((A * B) i j : ℤ) : ℚ) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℚ) from
          congrFun (congrFun hmap i) j)
    have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact Int.eq_one_or_neg_one_of_mul_eq_one hdet
end GroundTheory.Automorphic.GL2Classical
