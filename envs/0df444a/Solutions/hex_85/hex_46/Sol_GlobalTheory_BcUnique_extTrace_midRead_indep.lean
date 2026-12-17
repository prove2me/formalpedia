-- Prove2me | solution 1 for GlobalTheory.BcUnique.extTrace_midRead_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:11:22.193941+00:00
-- url     : https://prove2.me/submissions/c59dd418-2710-4ce3-9e41-5a9ba668c70b

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_6f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormReal
import Theorems.hex_2b.hex_22.Thm_GlobalTheory_BcUnique_isOpen_frmSet
import Theorems.hex_78.hex_21.Thm_GlobalTheory_BcUnique_mContDiffAt_midRead
import Theorems.hex_b0.hex_41.Thm_GlobalTheory_BcUnique_posDef_midRead
import Theorems.hex_b4.hex_85.Thm_GlobalTheory_BcUnique_holo_chgRead
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_HermFrame_extTrace_chg
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_HermFrame_extTrace_congr
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f3.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_g_self
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique
theorem _root_.solution (T : HermSeq A r s) (a b : T.κ) (i : A.ι) {v : V n}
    (hv : v ∈ frmSet T a i ∩ frmSet T b i) : extTrace (midRead T a i) v = extTrace (midRead T b i) v := by
  have ho : IsOpen (frmSet T a i ∩ frmSet T b i) := (isOpen_frmSet T a i).inter (isOpen_frmSet T b i)
  have e : midRead T b i =ᶠ[𝓝 v] fun w => chg (chgRead T a b i w) (midRead T a i w) := by
    filter_upwards [ho.mem_nhds hv] with w hw
    exact (T.trans a b _ ⟨hw.1.2, hw.2.2⟩).2.1
  have ht : ∀ᶠ x in 𝓝 v, (chgRead T a b i x).toBlocks₂₁ = 0 := by
    filter_upwards [ho.mem_nhds hv] with w hw
    exact T.tri a b _ ⟨hw.1.2, hw.2.2⟩
  have hg := holo_chgRead T a b i hv
  have hu : IsUnit (chgRead T a b i v).det := by
    have ha : (A.e i).symm v ∈ T.U a := hv.1.2
    have hb : (A.e i).symm v ∈ T.U b := hv.2.2
    have h1 : T.g a b ((A.e i).symm v) * T.g b a ((A.e i).symm v) = 1 := by
      rw [T.g_mul a b a _ ⟨⟨ha, hb⟩, ha⟩, T.g_self a _ ha]
    exact Matrix.isUnit_det_of_right_inverse h1
  rw [extTrace_congr e, extTrace_chg (mContDiffAt_midRead T a i hv.1) (posDef_midRead T a i hv.1)
    (hg.1.of_le (by norm_cast)) hu hg.2.self_of_nhds ht]
end GlobalTheory.BcUnique
