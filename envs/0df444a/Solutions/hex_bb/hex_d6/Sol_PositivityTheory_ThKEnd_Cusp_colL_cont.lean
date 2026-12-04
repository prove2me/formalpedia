-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.colL_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:15:47.025807+00:00
-- url     : https://prove2.me/submissions/6c12f5a6-f77b-41f4-8ca7-fe3f766ac7a4

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution (i : Fin d) {ρ : Matrix (Fin n) (Fin d) k → Fin d → k} {Y₀ : Matrix (Fin n) (Fin d) k} (h : ContinuousAt ρ Y₀) (v) :
    ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => colL i (ρ p.1) p.2) (Y₀, v) :=
  continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => by
    have h1 : ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => ρ p.1 b) (Y₀, v) :=
      ContinuousAt.comp (g := fun Y => ρ Y b) (f := Prod.fst) (continuousAt_pi.1 h b) continuousAt_fst
    exact (show Continuous fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => p.2 a i by fun_prop).continuousAt.mul h1
end PositivityTheory.ThKEnd.Cusp
