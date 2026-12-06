-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.ReproL.sec_mem_CE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:05.255487+00:00
-- url     : https://prove2.me/submissions/16dfbdc2-0d2e-4e83-88df-e74afd8ebdb7

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_02.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHolds
import Definitions.hex_c7.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproB
import Theorems.hex_db.hex_19.Thm_PositivityTheory_Rg_BcB_CG_ReproL_toFun_rho
import Theorems.hex_25.hex_87.Thm_P2M_PositivityTheory_Rg_BcB_CG_ReproL_exists_linv__f5228a6c7e2f
import Theorems.hex_92.hex_39.Thm_PositivityTheory_Rg_BcB_CG_ReproL_toFun_sec
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_CompanionTheory_RCalc_mul_mem_GLs
import Theorems.hex_fe.hex_ea.Thm_GlobalTheory_CompanionTheory_RCalc_unitary_mem_GLs
import Theorems.hex_d7.hex_01.Thm_GlobalTheory_CompanionTheory_WaveAll_mul_mem_GLs
import Theorems.hex_89.hex_53.Thm_GlobalTheory_CompanionTheory_WaveAll_unitary_mem_GLs
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproL
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.CG.ReproL
theorem _root_.solution (W : Submodule ℂ (Kinf E N → ℂ)) (hW : FiniteDimensional ℂ W) (v : InfinitePlace E)
    (φ : GA E N → ℂ) (hs : φ ∈ Sm E N) (hφ : ∀ g, (fun k : Kinf E N => φ (g * infGL E N (Unitary.toUnits k))) ∈ W)
    (g : GA E N) : sec W hW v φ hs hφ g ∈ CE (Mv W hW v) := by
  obtain ⟨s, L, hL⟩ := exists_linv' W hW v
  refine ⟨?_, fun y hy k => ?_⟩
  · have e : ∀ y ∈ GLs N, sec W hW v φ hs hφ g y = L (fun x : s => Bridge.along v g φ (y * (x : UN N).1)) := by
      intro y hy
      conv_lhs => rw [← hL (sec W hW v φ hs hφ g y)]
      congr 1
      funext x
      exact toFun_sec W hW v φ hs hφ g hy x
    refine ContDiffOn.congr ?_ e
    refine (L.restrictScalars ℝ).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun x => ?_)
    exact (contDiffOn_along v hs g).comp (GlobalTheory.CompanionTheory.RCalc.mulR (x : UN N).1).contDiff.contDiffOn
      fun z hz => GlobalTheory.CompanionTheory.RCalc.mul_mem_GLs hz (GlobalTheory.CompanionTheory.RCalc.unitary_mem_GLs _)
  · have hyk : y * k.1 ∈ GLs N := GlobalTheory.CompanionTheory.RCalc.mul_mem_GLs hy (GlobalTheory.CompanionTheory.RCalc.unitary_mem_GLs k)
    apply serre_vanishing_zero_trans
    intro u
    rw [toFun_rho, toFun_sec W hW v φ hs hφ g hyk, toFun_sec W hW v φ hs hφ g hy, inv_inv]
    congr 1
    show y * k.1 * u.1 = y * (k.1 * u.1)
    rw [mul_assoc]
end PositivityTheory.Rg.BcB.CG.ReproL
