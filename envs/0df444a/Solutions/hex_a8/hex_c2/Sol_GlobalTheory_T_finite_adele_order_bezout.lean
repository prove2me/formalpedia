-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_order_bezout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:22:35.566837+00:00
-- url     : https://prove2.me/submissions/5f935bfc-bacc-445e-aa2a-4d2cedfe5ace

import Mathlib
import Definitions.hex_61.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezout
import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezoutStatement
import Theorems.hex_04.hex_0f.Thm_GlobalTheory_AdeleRing_bezout_units_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (R : Set (FiniteAdeleRing (𝓞 E) E)), (∀ y, y ∈ R ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (y P) ≤ 1) →
    (∀ a b : FiniteAdeleRing (𝓞 E) E, ∃ u ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ r' ∈ R, a = r * (u * a + v * b) ∧ b = r' * (u * a + v * b)) ∧
    (∀ p ∈ R, ∀ q ∈ R, ∃ s ∈ R, ∃ t ∈ R, ∃ d ∈ R, ∃ d' ∈ R, (s + t * p) * d = 1 ∧ (s * q + t) * d' = 1) ∧
    (∀ c ∈ R, ∃ e ∈ R, ∃ d ∈ R, e * e = e ∧ e * c * d = e ∧ ∀ m ∈ R, ∀ m' ∈ R, m * m' = 1 → ∀ a ∈ R, ∃ d' ∈ R, (m + (1 - e) * c * a) * d' = 1) := by
  first | exact @GlobalTheory.AdeleRing.bezout_units_idempotent | exact GlobalTheory.AdeleRing.bezout_units_idempotent | (intros; apply GlobalTheory.AdeleRing.bezout_units_idempotent <;> assumption)
end _root_.GlobalTheory.T
