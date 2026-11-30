-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_coord_polynomial_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:40.330521+00:00
-- url     : https://prove2.me/submissions/8c57e314-448f-4b80-8dbe-c3284f9fd102

import Mathlib
import Definitions.hex_fd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalCoordPolynomialBaseChange
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ec.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalCoordPolynomialBaseChangeStatement
import Theorems.hex_60.hex_84.Thm_GlobalTheory_ClassFin_exists_coord_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F β : Type) [Field F] [Algebra ℚ F] [Fintype β] [DecidableEq β] (ω : Module.Basis β ℚ F) (τ : Type) (P : MvPolynomial τ F), ∃ Q : β → MvPolynomial (τ × β) ℚ, ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra R A] [Algebra F A] (b : Module.Basis β R A), (∀ i, b i = algebraMap F A (ω i)) → ∀ (x : τ → A) (k : β), b.repr (MvPolynomial.aeval x P) k = MvPolynomial.aeval (fun p : τ × β => b.repr (x p.1) p.2) (Q k) := by
  first | exact @GlobalTheory.ClassFin.exists_coord_polynomial | exact GlobalTheory.ClassFin.exists_coord_polynomial | (intros; apply GlobalTheory.ClassFin.exists_coord_polynomial <;> assumption)
end _root_.GlobalTheory.T
