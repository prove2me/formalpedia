-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.UnM.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:51:02.558941+00:00
-- url     : https://prove2.me/submissions/51749e9f-3d7b-4803-ba94-204155783782

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
import Theorems.hex_bb.hex_61.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace UnM
theorem _root_.solution {n : ℕ} {x y : Matrix (Fin n) (Fin n) (Cv v)} (hx : UnM x) (hy : UnM y) :
    UnM (x * y) := ⟨hx.1.mul hy.1, by rw [det_mul, map_mul, hx.2, hy.2, one_mul]⟩
end UnM
end CompanionTheory.D.Upq.DoubleCosetLemmas
