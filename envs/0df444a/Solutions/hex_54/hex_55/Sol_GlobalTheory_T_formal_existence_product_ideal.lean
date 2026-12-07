-- Prove2me | solution 1 for GlobalTheory.T.formal_existence_product_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:22:15.306476+00:00
-- url     : https://prove2.me/submissions/ab7594a2-b0ae-41db-82f4-8a8fbf544c21

import Mathlib
import Definitions.hex_d3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdeal
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_43.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdealStatement
import Theorems.hex_6f.hex_36.Thm_GlobalTheory_CompanionTheory_GE_NonPrime_statement_of_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))] (J J₁ J₂ : X.IdealSheafData), (∀ (U : X.affineOpens) (a b : Γ(X, U)), a ∈ J₁.ideal U → b ∈ J₂.ideal U → a * b ∈ J.ideal U) → Statement I J₁ → Statement I J₂ → Statement I J := by
  first | exact @GlobalTheory.CompanionTheory.GE.NonPrime.statement_of_mul_mem | exact GlobalTheory.CompanionTheory.GE.NonPrime.statement_of_mul_mem | (intros; apply GlobalTheory.CompanionTheory.GE.NonPrime.statement_of_mul_mem <;> assumption)
end _root_.GlobalTheory.T
