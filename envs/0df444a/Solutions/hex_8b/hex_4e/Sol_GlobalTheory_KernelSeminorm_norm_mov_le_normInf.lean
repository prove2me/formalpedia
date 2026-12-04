-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.norm_mov_le_normInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:35.031313+00:00
-- url     : https://prove2.me/submissions/8180c213-2140-48c1-a406-ddbf031711ab

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_KernelSeminorm_sum_norm_compAt_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution (g : GA D S) (h : GA D T) (u : RW T S) :
    ‖mov θ g h u‖ ≤ normInf θ T h * ‖u‖ * normInf θ S g⁻¹ := by
  have h0 : 0 ≤ normInf θ T h := by unfold normInf; positivity
  have h0' : 0 ≤ normInf θ S g⁻¹ := by unfold normInf; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun τ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 : ∑ k, ‖compAt θ τ (Formalism.L2.Theta.mt T h) i k‖ ≤ normInf θ T h :=
    (Finset.single_le_sum (f := fun i => ∑ k, ‖compAt θ τ (Formalism.L2.Theta.mt T h) i k‖) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans (sum_norm_compAt_le τ h)
  have h2 : ∑ l, ‖compAt θ τ (Formalism.L2.Theta.mt S g⁻¹) l j‖ ≤ normInf θ S g⁻¹ :=
    (Finset.sum_le_sum fun l _ => Finset.single_le_sum (f := fun j => ‖compAt θ τ (Formalism.L2.Theta.mt S g⁻¹) l j‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans (sum_norm_compAt_le τ g⁻¹)
  change ‖∑ l, (∑ k, compAt θ τ (Formalism.L2.Theta.mt T h) i k * u τ k l) * compAt θ τ (Formalism.L2.Theta.mt S g⁻¹) l j‖ ≤ _
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))))
    (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ k).trans (norm_le_pi_norm u τ)))
    (norm_nonneg _)
end GlobalTheory.KernelSeminorm
