-- Prove2me | solution 1 for GlobalTheory.ShFam.CombCurv.levi_wt_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:44:40.681308+00:00
-- url     : https://prove2.me/submissions/b7e39e71-97c5-4ef2-8fdc-5261476bf0eb

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_14.hex_fa.Thm_GlobalTheory_ProjVar_Var_holoOn_tv
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_d8.hex_0c.Thm_GlobalTheory_ZH_FrameNorm_tv_ne_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CombCurv
open ReciprocityTheory.L2DbarEstimates
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.ShFam.CombCurv
theorem _root_.solution {Δ : Y.Dv} {m : Var.Met Y σ Δ} (hm : Var.mSmooth Y σ Δ m) {c : AlgChart Y.str σ Y.dim}
    {g g' : Y.Fnˣ} {y : Pts Y σ} (hy : y ∈ c.e.source) (hg : y ∈ Var.eqnSet σ Δ g) (hg' : y ∈ Var.eqnSet σ Δ g')
    (ξ : Fin Y.dim → ℂ) : c.levi (m.wt g') y ξ = c.levi (m.wt g) y ξ :=
  AnRead.levi_eq_of_add_log (R := Y.an σ) ((Var.isOpen_eqnSet Δ g).inter (Var.isOpen_eqnSet Δ g'))
    ((hm.2 g).mono (fun _ hz => ⟨trivial, hz.1⟩)) (Var.holoOn_tv Δ g g') (fun _ hz => Var.tv_ne_zero hz.1 hz.2)
    (fun _ hz => Var.Met.wt_trans (hm.1 trivial) hz.1 hz.2) hy ⟨hg, hg'⟩ ξ
end GlobalTheory.ShFam.CombCurv
