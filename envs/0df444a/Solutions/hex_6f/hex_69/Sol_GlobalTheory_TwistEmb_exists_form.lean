-- Prove2me | solution 1 for GlobalTheory.TwistEmb.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:19.484236+00:00
-- url     : https://prove2.me/submissions/1fd55699-0fa2-4bca-a58f-3b8fc6ee105c

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CocycleTrivialOnProjectiveCover
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_e3.Thm_GlobalTheory_WeightGen_exists_mem_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.Points GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TwistEmb
namespace GlobalTheory.TwistEmb
theorem _root_.solution {O : Type} [CommRing O] {N : ℕ} {U : (PSpace O N).Opens} {q : PSpace O N} (hq : q ∈ U) :
    ∃ n, 0 < n ∧ ∃ F ∈ grading O N n, q ∈ Proj.basicOpen (grading O N) F ∧ Proj.basicOpen (grading O N) F ≤ U := by
  classical
  obtain ⟨_, ⟨r, rfl⟩, hqr, hrU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen (grading O N)) hq
  have hqr' : q ∈ ⨆ i : ℕ, Proj.basicOpen (grading O N) (GradedRing.proj (grading O N) i r) := by
    rw [← Proj.basicOpen_eq_iSup_proj]
    exact hqr
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hqr'
  obtain ⟨j, hj⟩ := exists_mem_chart O N q
  have hle : Proj.basicOpen (grading O N) (GradedRing.proj (grading O N) i r) ≤ U := by
    refine le_trans ?_ hrU
    rw [Proj.basicOpen_eq_iSup_proj (grading O N) r]
    exact le_iSup (fun k => Proj.basicOpen (grading O N) (GradedRing.proj (grading O N) k r)) i
  have hmem : GradedRing.proj (grading O N) i r ∈ grading O N i := by
    rw [GradedRing.proj_apply]
    exact SetLike.coe_mem _
  refine ⟨i + 1, Nat.succ_pos i, GradedRing.proj (grading O N) i r * MvPolynomial.X j,
    SetLike.mul_mem_graded hmem (X_mem O N j), ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hj⟩
  · rw [Proj.basicOpen_mul]
    exact inf_le_left.trans hle
end GlobalTheory.TwistEmb
