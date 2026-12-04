-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.glChar_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:52.104906+00:00
-- url     : https://prove2.me/submissions/56451578-badf-4c0f-9cbd-c91bcf254de1

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
variable {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
theorem _root_.solution (μ : Fin r → ℤ) (a : Fin r → ℂ) (s : Equiv.Perm (Fin r)) : glChar μ (a ∘ s) = glChar μ a := by
  have h1 := Matrix.det_permute s (Matrix.of fun i j => a i ^ (μ j + (j.rev : ℕ)))
  have h2 := Matrix.det_permute s (Matrix.of fun i j : Fin r => a i ^ (j.rev : ℕ))
  have hs : ((Equiv.Perm.sign s : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (Equiv.Perm.sign s).ne_zero
  exact (congrArg₂ (· / ·) h1 h2).trans (mul_div_mul_left _ _ hs)
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
