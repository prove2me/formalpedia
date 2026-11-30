-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.polynomial_coefficient_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:52.183573+00:00
-- url     : https://prove2.me/submissions/cb6d9e5e-32df-4e87-873f-1bed7dd649cd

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
import Theorems.hex_83.hex_ce.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Bd_lin
import Theorems.hex_bc.hex_6c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Bd_word
import Theorems.hex_cc.hex_67.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Bd_bound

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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (X : PJ D B P j) (hSM : SubMul X) {wL w0 : WeightFamilies.Wt D j} {N : ℕ} (w : Fin N → B.Cusp j wL)
    (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j w0) (σ : B.KO →+* ℂ)
    (z : ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j (wtIter wadd wL w0 (∑ i, al i)))
    (hz : ∀ β, X.inc _ (z β) = (zPoly X w al θ).coeff β) :
    ∑ γ ∈ z.support, B.supN j _ σ (z γ) ≤ (∑ k, B.supN j wL σ (w k)) ^ (∑ i, al i) * B.supN j w0 σ θ := by
  have h0 : ∀ w : WeightFamilies.Wt D j, B.supN j w σ 0 = 0 := fun w => (B.supN_eq_zero j w σ 0).mpr rfl
  have hnn : ∀ (w : WeightFamilies.Wt D j) x, 0 ≤ B.supN j w σ x := fun w x => B.supN_nonneg j w σ x
  have hadd : ∀ (w : WeightFamilies.Wt D j) x y, B.supN j w σ (x + y) ≤ B.supN j w σ x + B.supN j w σ y :=
    fun w x y => B.supN_add j w σ x y
  have hmul : ∀ (w w' : WeightFamilies.Wt D j) (F : B.Cusp j w) (F' : B.Cusp j w'), ∃ H : B.Cusp j (wadd w w'),
      (X.inc _).toAddMonoidHom H = (X.inc w).toAddMonoidHom F * (X.inc w').toAddMonoidHom F' ∧
        B.supN j _ σ H ≤ B.supN j w σ F * B.supN j w' σ F' := by
    intro w w' F F'
    obtain ⟨H, hH⟩ := X.inc_mul w w' F F'
    exact ⟨H, hH.symm, hSM σ w w' F F' H hH.symm⟩
  have hs : ∀ i : Fin (WeightFamilies.dimY D j), Bd (fun w => (X.inc w).toAddMonoidHom) (fun w => B.supN j w σ) wL
      (∑ k, MvPolynomial.X (i.succ, k) * MvPolynomial.C (X.inc wL (w k))) (∑ k, B.supN j wL σ (w k)) :=
    fun i => Bd_lin h0 hadd (fun k => (i.succ, k)) w
  have hw := Bd_word h0 hnn hadd hmul _ _ hs θ al
  exact Bd_bound _ (X.inc_inj _) _ _ hw z hz
end Formalism.MainNotions.Gaps.SizeBoundsAlt
