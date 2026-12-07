-- Prove2me | solution 1 for GlobalTheory.SWLink.Conj.mem_ratU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:44.209776+00:00
-- url     : https://prove2.me/submissions/9468397f-fed0-43f2-9e88-f451bf1b2135

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupConjHermitianAutomorphisms
import Theorems.hex_89.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_cj
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_af.hex_85.Thm_GlobalTheory_SWLink_cj_rat
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
noncomputable section
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Conj
variable {D : D7}
namespace GlobalTheory.SWLink.Conj
theorem _root_.solution (V : HSp D) (h : UD D (-V.gram)) : h ∈ ratU D.sp.cm.sig (-V.gram) ↔ conjEquiv V h ∈ GQ V := by
  constructor
  · rintro ⟨γ, hγ⟩
    rw [mem_GQ_iff]
    refine ⟨γ.1.map D.sp.cm.sig, ?_⟩
    have h1 : (rat γ.1 : Mx D V.rank V.rank) = umat h := congrArg Units.val hγ
    show (rat (γ.1.map D.sp.cm.sig) : Mx D V.rank V.rank) = cj (umat h)
    rw [← h1, cj_rat]
  · rintro ⟨γ, -, hγ⟩
    refine ⟨Matrix.GeneralLinearGroup.map (D.sp.cm.sig : D.host.E →+* D.host.E) γ, Units.ext ?_⟩
    have h1 : (rat γ.1 : Mx D V.rank V.rank) = cj (umat h) := congrArg Units.val hγ
    show (rat (γ.1.map D.sp.cm.sig) : Mx D V.rank V.rank) = umat h
    rw [← cj_rat, h1, cj_cj]
end GlobalTheory.SWLink.Conj
