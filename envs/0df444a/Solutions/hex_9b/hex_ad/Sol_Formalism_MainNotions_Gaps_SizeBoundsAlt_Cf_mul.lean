-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Cf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:48.127887+00:00
-- url     : https://prove2.me/submissions/73284363-1b3e-4dc6-b721-973bc144aeee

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
import Theorems.hex_b3.hex_91.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_polynomial_eq_sum_monomials
import Theorems.hex_3d.hex_26.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_sum
import Theorems.hex_86.hex_f8.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_monomial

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
    {w w' : W} {p q : MvPolynomial ι R} (hp : Cf inc Pr w p) (hq : Cf inc Pr w' q) :
    Cf inc Pr (add w w') (p * q) := by
  classical
  obtain ⟨c, c1, c2⟩ := hp
  obtain ⟨c', c1', c2'⟩ := hq
  have hpq : p * q = ∑ a ∈ c.support, ∑ b ∈ c'.support,
      MvPolynomial.monomial (a + b) (inc w (c a) * inc w' (c' b)) := by
    conv_lhs => rw [polynomial_eq_sum_monomials c c1, polynomial_eq_sum_monomials c' c1']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul]
  rw [hpq]
  refine gp_Cf_sum p0 padd _ _ fun a _ => gp_Cf_sum p0 padd _ _ fun b _ => ?_
  obtain ⟨H, H1, H2⟩ := pmul w w' (c a) (c' b) (c2 a) (c2' b)
  rw [← H1]
  exact gp_Cf_monomial p0 _ _ H H2
end Formalism.MainNotions.Gaps.SizeBoundsAlt
