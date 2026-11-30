-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_linSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:52.724429+00:00
-- url     : https://prove2.me/submissions/970e1f28-3336-4f91-873b-b862ad109318

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e1.hex_82.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_hasSubst_lin
import Theorems.hex_8d.hex_2b.Thm_Formalism_L2_Th1_G_linSubHom_apply
import Theorems.hex_ab.hex_04.Thm_Formalism_L2_Th1_G_linSub_C
import Theorems.hex_1f.hex_1a.Thm_Formalism_L2_Th1_G_linSub_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
theorem _root_.solution {n m p : Type} [Finite n] [Fintype m] [Fintype p] (A : n → m → K)
    (B : m → p → K) (f : MvPowerSeries n K) :
    linSub B (linSub A f) = linSub (fun i x => ∑ w, A i w * B w x) f := by
  unfold linSub
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_lin A) (hasSubst_lin B)]
  congr 1
  funext i
  rw [← linSub, ← linSubHom_apply, map_sum]
  simp only [map_mul, linSubHom_apply, linSub_X]
  have hc : ∀ w, linSubHom B (MvPowerSeries.C (A i w)) = MvPowerSeries.C (A i w) := fun w => by
    rw [linSubHom_apply, linSub_C]
  simp only [hc, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [linSub_C]
  ring
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
