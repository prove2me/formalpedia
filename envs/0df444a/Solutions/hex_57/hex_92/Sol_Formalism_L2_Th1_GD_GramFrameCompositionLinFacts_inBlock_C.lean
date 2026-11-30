-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.inBlock_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:47.101793+00:00
-- url     : https://prove2.me/submissions/0756d841-6039-4fb9-a514-54ebe238ee29

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
theorem _root_.solution {ι B : Type} (k : B) (r : K) :
    inBlock k (MvPowerSeries.C r : MvPowerSeries ι K) = MvPowerSeries.C r := by
  have hs : MvPowerSeries.HasSubst (fun i : ι => (MvPowerSeries.X (k, i) : MvPowerSeries (B × ι) K)) := by
    classical
    refine ⟨fun s => by simp, fun dd => ?_⟩
    refine Set.Subsingleton.finite ?_
    intro s hs t ht
    by_contra hne
    apply hs
    rw [MvPowerSeries.coeff_X, if_neg]
    rintro rfl
    apply ht
    rw [MvPowerSeries.coeff_X, if_neg]
    intro h
    exact hne (Prod.ext_iff.mp (Finsupp.single_left_injective one_ne_zero h)).2
  unfold inBlock
  rw [← MvPowerSeries.coe_substAlgHom hs]
  first
    | exact (MvPowerSeries.substAlgHom hs).commutes r
    | simpa using (MvPowerSeries.substAlgHom hs).commutes r
    | simp [← MvPowerSeries.algebraMap_apply']
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
