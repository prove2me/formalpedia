-- Prove2me | solution 1 for GlobalTheory.T.etaleHomotopyInvariant_integral_killed_of_lowerDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:09:53.804581+00:00
-- url     : https://prove2.me/submissions/521c905b-4bbd-4a11-8efe-2a353f267214

import Mathlib
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantIntegralKilledOfLowerDim
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_b6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnionStatement
import Definitions.hex_2d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantIntegralKilledOfLowerDimStatement
import Theorems.hex_49.hex_55.Thm_GlobalTheory_hInv_of_integral_killed_of_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (d : ℕ), (∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R], IsUnit (q : R) → ringKrullDim R < d → HInv q R) → ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra.FiniteType ℤ D], IsUnit (q : D) → ringKrullDim D ≤ d → ∀ (E : Type) [CommRing E] [Algebra D E] [Algebra.IsIntegral D E] (s : D), s ≠ 0 → algebraMap D E s = 0 → HInv q E := by
  first | (exact @GlobalTheory.hInv_of_integral_killed_of_lower) | (exact GlobalTheory.hInv_of_integral_killed_of_lower) | (intros; apply GlobalTheory.hInv_of_integral_killed_of_lower  <;> assumption)
end _root_.GlobalTheory.T
