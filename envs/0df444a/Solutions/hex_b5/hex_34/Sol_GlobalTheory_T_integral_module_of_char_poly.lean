-- Prove2me | solution 1 for GlobalTheory.T.integral_module_of_char_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:25.286616+00:00
-- url     : https://prove2.me/submissions/f4606ba2-c942-40e4-b2bb-f3be693da00c

import Mathlib
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPoly
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPolyStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_20.hex_f2.Thm_GlobalTheory_isIntMod_of_monic_dvd_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℂ A] (Z : Subalgebra ℂ A) (I : Submodule ℂ A) (H : A), (∀ i ∈ I, H * i ∈ I) → ∀ (N : ℕ) (c q : ℕ → A), c N = 1 → (∀ k ≤ N, c k ∈ Z) → (∀ u : ℂ, ∑ k ∈ Finset.range (N + 1), u ^ k • c k - (u • (1 : A) + H) * ∑ k ∈ Finset.range N, u ^ k • q k ∈ I) → IsIntMod Z I H := by
  first | exact @GlobalTheory.isIntMod_of_monic_dvd_affine | exact GlobalTheory.isIntMod_of_monic_dvd_affine | (intros; apply GlobalTheory.isIntMod_of_monic_dvd_affine <;> assumption)
end _root_.GlobalTheory.T
