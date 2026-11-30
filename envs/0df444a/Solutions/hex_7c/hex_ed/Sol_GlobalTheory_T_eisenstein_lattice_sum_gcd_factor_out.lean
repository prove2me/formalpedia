-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_lattice_sum_gcd_factor_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:00:00.365604+00:00
-- url     : https://prove2.me/submissions/06243b40-93c9-4ede-be67-5d2789a8ea93

import Mathlib
import Definitions.hex_79.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeSumGcdFactorOut
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeSumGcdFactorOutStatement
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_EisM_lattice_sum_gcd_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (j L : ℕ) (s : ℝ) (φ : DirichletCharacter ℂ L) (τ : ℍ), 2 ≤ j → 0 < s → 0 < L → ∑' x : ℤ × ℤ, latF L (fun _ => 1) φ x * trm j s ((x.1 : ℂ) * τ + x.2) = LSeries (fun n => φ n) (j + 2 * s) * ∑' x : {x : ℤ × ℤ // IsCoprime x.1 x.2 ∧ (L : ℤ) ∣ x.1}, φ (x.1.2 : ZMod L) * trm j s ((x.1.1 : ℂ) * τ + x.1.2) := by
  first | exact @GlobalTheory.EisM.lattice_sum_gcd_out | exact GlobalTheory.EisM.lattice_sum_gcd_out | (intros; apply GlobalTheory.EisM.lattice_sum_gcd_out <;> assumption)
end _root_.GlobalTheory.T
