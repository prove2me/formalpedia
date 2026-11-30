-- Prove2me | solution 1 for BaseChangeColon.homogeneous_sum_linear_change_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:34.126272+00:00
-- url     : https://prove2.me/submissions/7c1a5abd-0f48-4edc-b2ba-5704c4eb536d

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Definitions.hex_ae.hex_ee.Def_Development_WeilBound_CoreStatements_IdealCycleValues_HomogeneousSumLinearChangeClasses
import Theorems.hex_93.hex_63.Thm_BaseChangeColon_evL_eq
import Theorems.hex_1f.hex_47.Thm_BaseChangeColon_subst_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
namespace BaseChangeColon
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] (d : ℕ) (n : List G → ℝ), (∀ l l', l.Perm l' → n l = n l') → (∀ b b' l, l.length + 1 = d → n ((b + b') :: l) = n (b :: l) + n (b' :: l)) → ∀ (σ σ' : Type) [Fintype σ] (cls : σ → G) (M : σ' → σ → ℤ) (H : MvPolynomial σ' ℝ) (m : ℕ), H.IsHomogeneous m → ∀ Q : List G, m + Q.length = d → (∑ μ ∈ H.support, H.coeff μ * n ((μ.toMultiset.map fun t => ∑ i, M t i • cls i).toList ++ Q)) = ∑ μ ∈ (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H).support, (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H).coeff μ * n ((μ.toMultiset.map cls).toList ++ Q) := by
  intro G _ d n hperm hadd σ σ' _ cls M H m hH Q hQ
  exact (BaseChangeColon.subst_abs d n hperm hadd cls M H m hH Q hQ).trans
    (BaseChangeColon.evL_eq _ _).symm
end BaseChangeColon
