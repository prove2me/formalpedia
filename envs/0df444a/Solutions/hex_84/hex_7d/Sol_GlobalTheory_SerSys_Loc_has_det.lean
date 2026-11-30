-- Prove2me | solution 1 for GlobalTheory.SerSys.Loc.has_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:59.580049+00:00
-- url     : https://prove2.me/submissions/bdf67bf3-88d5-4e30-bde1-8a7181a275c3

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_13.hex_47.Thm_GlobalTheory_SerSys_Loc_detCharacter_mem_principalCongruenceFixedVectors
import Theorems.hex_11.hex_1d.Thm_GlobalTheory_SerSys_Loc_actK_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
open GlobalTheory.SerSys.Loc
open Matrix.GeneralLinearGroup
variable {μ : ℚ_[g]ˣ →* ℂˣ} {χ : (ZMod g)ˣ →* ℂˣ} (h : TamePart μ χ) {n : ℕ}
include h
namespace GlobalTheory.SerSys.Loc
theorem _root_.solution (S : Sys g) (f : (ZMod g)[X]) : Has S (Model.detRep n μ) f ↔ CharIn S χ n f := by
  refine ⟨fun ⟨v, _, hv⟩ => ?_, fun hf => ⟨1, detCharacter_mem_principalCongruenceFixedVectors h 1, by rwa [actK_det h, mul_one]⟩⟩
  rw [actK_det h] at hv
  exact left_ne_zero_of_mul hv
end GlobalTheory.SerSys.Loc
