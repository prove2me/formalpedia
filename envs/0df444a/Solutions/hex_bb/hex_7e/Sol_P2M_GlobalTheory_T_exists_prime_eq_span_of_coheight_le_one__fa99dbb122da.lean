-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_prime_eq_span_of_coheight_le_one__fa99dbb122da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:57:02.279984+00:00
-- url     : https://prove2.me/submissions/b5189715-e1ee-481f-b730-710ee44330e3

import Mathlib
import Definitions.hex_85.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeEqSpanOfCoheightLeOne
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeEqSpanOfCoheightLeOneStatement
import Theorems.hex_df.hex_cd.Thm_GlobalTheory_exists_prime_eq_span_of_coheight_le_one
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (X : Scheme.{0}) (q : X ⟶ Sp R), GeneralizingMap q → ∀ x : X, Order.coheight x ≤ 1 → (q x).asIdeal ≠ ⊥ → ∃ π : R, Prime π ∧ (q x).asIdeal = Ideal.span {π} := by
  first | exact @GlobalTheory.exists_prime_eq_span_of_coheight_le_one | exact GlobalTheory.exists_prime_eq_span_of_coheight_le_one | (intros; apply GlobalTheory.exists_prime_eq_span_of_coheight_le_one <;> assumption)
end _root_.GlobalTheory.T
