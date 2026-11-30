-- Prove2me | solution 1 for GlobalTheory.T.homogeneous_class_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:14:55.813902+00:00
-- url     : https://prove2.me/submissions/09e91a4a-74bc-45fe-86d1-c71197c17a79

import Mathlib
import Definitions.hex_ef.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousClassSubstitution
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousClassSubstitutionStatement
import Theorems.hex_e7.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_subst_abs_list


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] (d : ℕ) (n : List G → ℝ), (∀ l l', l.Perm l' → n l = n l') → (∀ b b' l, l.length + 1 = d → n ((b + b') :: l) = n (b :: l) + n (b' :: l)) → ∀ (σ σ' : Type) [Fintype σ] (cls : σ → G) (M : σ' → σ → ℤ) (H : MvPolynomial σ' ℝ) (m : ℕ), H.IsHomogeneous m → ∀ Q : List G, m + Q.length = d → (∑ μ ∈ H.support, H.coeff μ * n ((μ.toMultiset.map fun t => ∑ i, M t i • cls i).toList ++ Q)) = ∑ μ ∈ (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H).support, (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H).coeff μ * n ((μ.toMultiset.map cls).toList ++ Q) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.subst_abs_list | exact GlobalTheory.CompanionTheory.Ar.Num.subst_abs_list | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.subst_abs_list <;> assumption)
end _root_.GlobalTheory.T
