-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.smooth_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:18:41.836496+00:00
-- url     : https://prove2.me/submissions/4c341776-efa3-47f1-bf93-6ae495babcdc

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_c6.hex_8f.Thm_PositivityTheory_UnitaryDecomposition_Com_emb_mem
import Theorems.hex_f0.hex_86.Thm_PositivityTheory_UnitaryDecomposition_Com_contDiff_emb
import Theorems.hex_61.hex_2a.Thm_PositivityTheory_UnitaryDecomposition_Com_intertw_mat
import Theorems.hex_8f.hex_94.Thm_CompanionTheory_D_Upq_Sm_SmOn_clm
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mem
import Theorems.hex_a9.hex_84.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_clm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_b3.hex_e9.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_emb_mem
import Theorems.hex_04.hex_a8.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm
import Theorems.hex_9e.hex_35.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_clm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
variable {e} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {P : H →L[ℂ] H'}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hF : Fits ε ε' e) (hP : Intertw ε' e π σ P) {η : H} (hη : η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π) :
    P η ∈ PI.PhMeasCore.smoothVecs (Jm ε') σ := by
  have h1 : IsSm (PI.PhMeasCore.UH (Jm ε)) π η := hη
  have h2 := (SmOn.comp h1 (contDiff_emb (e := e)) (B := PI.PhMeasCore.UH (Jm ε')) fun h hh => emb_mem hF hh).clm
    (P.restrictScalars ℝ)
  exact SmOn.congr h2 fun h hh => (intertw_mat hP hh η).symm
end PositivityTheory.UnitaryDecomposition.Com
