-- Prove2me | solution 1 for UpperTheory.TP.RP.Der.fact_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:40:53.614637+00:00
-- url     : https://prove2.me/submissions/f5601a79-91a4-4e4b-a468-b318bdd2bab9

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_70.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealLift
noncomputable section
open UpperTheory UpperTheory.TP UpperTheory.TP.RP UpperTheory.TP.RP.Der
variable {R : Type} [CommRing R] [Algebra ℂ R]
namespace UpperTheory.TP.RP.Der
theorem _root_.solution {i j : ℕ} :
    (((i + j).factorial : ℂ))⁻¹ * ((i + j).choose i : ℂ) = ((i.factorial : ℂ))⁻¹ * ((j.factorial : ℂ))⁻¹ := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have h' : ((i + j).choose i : ℂ) * i.factorial * j.factorial = (i + j).factorial := by exact_mod_cast h
  have a : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have b : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have f : ((i + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (i + j).factorial_ne_zero
  rw [inv_mul_eq_div, div_eq_iff f, ← h']
  field_simp
end UpperTheory.TP.RP.Der
