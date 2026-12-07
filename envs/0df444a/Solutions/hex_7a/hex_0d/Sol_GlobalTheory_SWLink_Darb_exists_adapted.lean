-- Prove2me | solution 1 for GlobalTheory.SWLink.Darb.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:30.61219+00:00
-- url     : https://prove2.me/submissions/9af43304-dee9-404b-b252-643835ee1a1f

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxBasisAdaptedCoordinates
import Theorems.hex_0c.hex_7f.Thm_GlobalTheory_SWLink_Darb_coEquiv_rat
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_cf.hex_26.Thm_Formalism_L2_NCov_exists_pt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b3.hex_1c.Thm_GlobalTheory_SWLink_coord_zero
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_SWLink_exists_pt
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_SWLink_pt_anti_iff
import Theorems.hex_6b.hex_4f.Thm_GlobalTheory_SWLink_pt_diag_iff
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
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
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Darb
variable {D : D7} {m n d : ℕ}
namespace GlobalTheory.SWLink.Darb
theorem _root_.solution (D : D7) (n : ℕ) (V : HSp D) (J : Matrix (Fin n) (Fin n) D.host.E)
    (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) (T : GL (Fin (n + n)) D.host.E)
    (hT : IsWittBasis D.sp.cm.sig J 1 T) (hG : T.1ᵀ * J₂ * T.1.map D.sp.cm.sig = GlobalTheory.StdUnn.Jst D n)
    (d : ℕ) (ε : Module.Basis (Fin d) D.host.F D.host.E) :
    ∃ co : Dbx V J₂ d, IsAdapted D.sp.cm.sig co ∧ IsCoord V T ε co := by
  refine ⟨co V hG ε, ⟨coEquiv_rat V T ε, fun u hu => ?_, fun u hu => ?_⟩, fun q x => ?_⟩
  · obtain ⟨q, x, rfl⟩ := exists_pt T u
    obtain rfl := (pt_diag_iff hT q x).1 hu
    exact (congrArg Prod.fst (coEquiv_pt V T ε q 0)).trans (coord_zero ε)
  · obtain ⟨q, x, rfl⟩ := exists_pt T u
    obtain rfl := (pt_anti_iff hT q x).1 hu
    refine (congrArg Prod.snd (coEquiv_pt V T ε 0 x)).trans ?_
    rw [Matrix.mul_zero, neg_zero, cj_zero]
    exact coord_zero _
  · refine ⟨congrArg Prod.fst (coEquiv_pt V T ε q x), fun x' => ?_⟩
    exact (congrArg (fun p => coord ε x' ⬝ᵥ Prod.snd p) (coEquiv_pt V T ε q x)).trans (coord_dot_gram V ε x' q)
end GlobalTheory.SWLink.Darb
