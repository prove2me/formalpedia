-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Bd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:45.542203+00:00
-- url     : https://prove2.me/submissions/a4f97249-b414-4548-acaf-12d53a947d5f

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
import Theorems.hex_a0.hex_18.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_bound_mono_of_le
import Theorems.hex_8e.hex_a6.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_bound_nonneg_alt
import Theorems.hex_49.hex_eb.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_bound_sum_alt
import Theorems.hex_f5.hex_9a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_bound_monomial
import Theorems.hex_b3.hex_91.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_polynomial_eq_sum_monomials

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
    {w w' : W} {p q : MvPolynomial ι R} {B B' : ℝ} (hp : Bd inc n w p B) (hq : Bd inc n w' q B') :
    Bd inc n (add w w') (p * q) (B * B') := by
  classical
  have hB' := bound_nonneg_alt hnn hq
  obtain ⟨c, c1, c2⟩ := hp
  obtain ⟨c', c1', c2'⟩ := hq
  have hpq : p * q = ∑ a ∈ c.support, ∑ b ∈ c'.support,
      MvPolynomial.monomial (a + b) (inc w (c a) * inc w' (c' b)) := by
    conv_lhs => rw [polynomial_eq_sum_monomials c c1, polynomial_eq_sum_monomials c' c1']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul]
  rw [hpq]
  have key : Bd inc n (add w w') (∑ a ∈ c.support, ∑ b ∈ c'.support,
      MvPolynomial.monomial (a + b) (inc w (c a) * inc w' (c' b)))
      (∑ a ∈ c.support, ∑ b ∈ c'.support, n w (c a) * n w' (c' b)) := by
    refine bound_sum_alt h0 hadd _ _ _ fun a _ => bound_sum_alt h0 hadd _ _ _ fun b _ => ?_
    obtain ⟨H, H1, H2⟩ := hmul w w' (c a) (c' b)
    rw [← H1]
    exact bound_mono_of_le (bound_monomial h0 _ _ H) H2
  refine bound_mono_of_le key ?_
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul c2 c2' (Finset.sum_nonneg fun _ _ => hnn _ _)
    ((Finset.sum_nonneg fun _ _ => hnn _ _).trans c2)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
