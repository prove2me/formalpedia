-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.gramFrameComposition_mvExp_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:23:45.156032+00:00
-- url     : https://prove2.me/submissions/d8c1af8d-566a-4d38-8edc-5a2a710fbf96

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_15.hex_5f.Thm_Formalism_L2_Th1_G_HurwitzJetIntegrality_coeff_inBlock_embDomain
import Theorems.hex_6c.hex_fe.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_inBlock_mvExp
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_9b.hex_d9.Thm_P2M_Formalism_L2_Th1_C_formalExpLaws__2cc2f6cc9e35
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
variable [CharZero K]
namespace Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
theorem _root_.solution {ι : Type} [Finite ι] {f : MvPowerSeries ι K}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    tens4 (mvExp f) = mvExp (∑ k : Fin 4, inBlock k f) := by
  classical
  have hcc : ∀ k : Fin 4, MvPowerSeries.constantCoeff (inBlock k f) = 0 := fun k => by
    have h := Formalism.L2.Th1.G.HurwitzJetIntegrality.coeff_inBlock_embDomain k f 0
    rw [Finsupp.embDomain_zero] at h
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  obtain ⟨h0, _, hadd, _⟩ := formalExpLaws' K (Fin 4 × ι)
  unfold tens4
  simp only [inBlock_mvExp _ hf]
  have key : ∀ s : Finset (Fin 4),
      ∏ k ∈ s, mvExp (inBlock k f) = mvExp (∑ k ∈ s, inBlock k f) := by
    intro s
    refine Finset.induction_on s (by simp [h0]) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hadd _ _ (hcc a) ?_]
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => hcc k
  exact key Finset.univ
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
