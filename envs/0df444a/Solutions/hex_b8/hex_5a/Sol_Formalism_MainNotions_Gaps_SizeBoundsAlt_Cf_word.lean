-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Cf_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:40:34.552785+00:00
-- url     : https://prove2.me/submissions/5b284d99-ea55-4318-86ff-c7e31ab344fa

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
import Theorems.hex_37.hex_db.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Cf_C
import Theorems.hex_1b.hex_7c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_prod_pow_mul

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
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
variable {inc Pr}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (p0 : ∀ w, Pr w 0) (padd : ∀ w x y, Pr w x → Pr w y → Pr w (x + y)) {add : W → W → W}
    (pmul : ∀ w w' (F : G w) (F' : G w'), Pr w F → Pr w' F' →
      ∃ H : G (add w w'), inc _ H = inc w F * inc w' F' ∧ Pr _ H)
    {wL wθ : W} {I : Type} [Fintype I] (s : I → MvPolynomial ι R) (hs : ∀ i, Cf inc Pr wL (s i))
    (θ : G wθ) (hθ : Pr wθ θ) (al : I → ℕ) :
    Cf inc Pr (wtIter add wL wθ (∑ i, al i)) ((∏ i, s i ^ al i) * MvPolynomial.C (inc wθ θ)) :=
  gp_Cf_prod_pow_mul p0 padd pmul Finset.univ s hs (Cf_C p0 wθ θ hθ) al
end Formalism.MainNotions.Gaps.SizeBoundsAlt
