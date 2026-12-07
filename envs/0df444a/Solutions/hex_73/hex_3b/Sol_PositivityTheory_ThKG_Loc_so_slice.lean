-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.so_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:10.825673+00:00
-- url     : https://prove2.me/submissions/25b70261-ba2f-4e23-b8f2-f7a7c87e0bc0

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Theorems.hex_c9.hex_c4.Thm_PositivityTheory_ThKG_Loc_pure_ne
import Theorems.hex_bd.hex_bf.Thm_PositivityTheory_ThKG_Loc_pure_upd_zero
import Theorems.hex_00.hex_a7.Thm_PositivityTheory_ThKG_Loc_vac_ne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_2a.Thm_PositivityTheory_ThKF_exists_factorOp
import Theorems.hex_80.hex_6c.Thm_PositivityTheory_ThKG_Loc_Side_std
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (h : M.IsGood B.ψ) {f : SInf F _} (hf : f ≠ 0) {x} (hx : pure f (Function.update M.vac B.v₁ x) ∈ M.So B.ψ B.τ₁) :
    x ∈ Submodule.span ℂ (M.SoLoc B.ψ B.τ₁) := by
  obtain ⟨N, hN⟩ := (Submodule.span ℂ (M.SoLoc B.ψ B.τ₁)).exists_isCompl
  let π : Module.End ℂ (Fl F B.v₁ n d) := N.subtype ∘ₗ N.linearProjOfIsCompl _ hN.symm
  obtain ⟨O, hO⟩ := exists_factorOp B.v₁ π
  have k : M.So B.ψ B.τ₁ ≤ LinearMap.ker O := Submodule.span_le.2 (by
    rintro _ ⟨g, φ, -, h2, h3, rfl⟩
    have st : Std φ := (h2.and h.std).mono fun _ h => h.1.trans h.2
    have : π (φ B.v₁) = 0 := by
      exact congrArg N.subtype ((Submodule.linearProjOfIsCompl_apply_eq_zero_iff hN.symm).2 (Submodule.subset_span h3))
    show O _ = 0
    rw [hO g φ st, this, pure_upd_zero g st])
  have st : ∀ y, Std (Function.update M.vac B.v₁ y) := fun y =>
    (h.std.and (Filter.eventually_cofinite_ne B.v₁)).mono fun u hu => (Function.update_of_ne hu.2 ..).trans hu.1
  have z : O _ = 0 := k hx
  rw [hO f _ (st x), Function.update_self, Function.update_idem] at z
  have p0 : π x = 0 := by
    by_contra hn
    refine pure_ne hf (fun u => ?_) (st _) z
    by_cases e : u = B.v₁
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact vac_ne h u
  have : N.linearProjOfIsCompl _ hN.symm x = 0 := Subtype.ext p0
  exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hN.symm).1 this
end PositivityTheory.ThKG.Loc
