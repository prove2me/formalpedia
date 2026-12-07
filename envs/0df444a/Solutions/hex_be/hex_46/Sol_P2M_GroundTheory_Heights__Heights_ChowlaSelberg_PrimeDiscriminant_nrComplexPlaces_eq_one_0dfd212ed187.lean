-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:05.663484+00:00
-- url     : https://prove2.me/submissions/97f91289-d421-4cbd-acec-20a6ffb15a0c

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace PrimeDiscriminant
theorem _root_.solution (S : PrimeDiscriminant K) :
    InfinitePlace.nrComplexPlaces K = 1 := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K] at h1
  have h2 := sign_discr (K := K)
  have hd : (0 : ℤ) < S.d := by exact_mod_cast S.prime.pos
  rw [S.discr_eq, Int.sign_neg, Int.sign_eq_one_of_pos hd] at h2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show InfinitePlace.nrComplexPlaces K ≤ 1 by omega)
    with h | h
  · rw [h] at h2
    norm_num at h2
  · exact h
end PrimeDiscriminant
end GroundTheory.Heights₂.Heights.ChowlaSelberg
