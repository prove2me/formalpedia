-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Bd_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:41.511589+00:00
-- url     : https://prove2.me/submissions/225abd42-ff11-4f4c-9b1d-0879aa74ba1e

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_37.hex_75.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Bd_C
import Theorems.hex_e9.hex_8d.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_bound_prod_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
variable {inc n}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (h0 : ∀ w, n w 0 = 0) (hnn : ∀ w x, 0 ≤ n w x) (hadd : ∀ w x y, n w (x + y) ≤ n w x + n w y)
    {add : W → W → W}
    (hmul : ∀ w w' (F : G w) (F' : G w'), ∃ H : G (add w w'), inc _ H = inc w F * inc w' F' ∧ n _ H ≤ n w F * n w' F')
    {wL wθ : W} {I : Type} [Fintype I] (s : I → MvPolynomial ι R) (S : ℝ) (hs : ∀ i, Bd inc n wL (s i) S)
    (θ : G wθ) (al : I → ℕ) :
    Bd inc n (wtIter add wL wθ (∑ i, al i)) ((∏ i, s i ^ al i) * MvPolynomial.C (inc wθ θ))
      (S ^ (∑ i, al i) * n wθ θ) :=
  bound_prod_pow_mul h0 hnn hadd hmul Finset.univ s hs (Bd_C h0 wθ θ) al
end Formalism.MainNotions.Gaps.SizeBoundsAlt
