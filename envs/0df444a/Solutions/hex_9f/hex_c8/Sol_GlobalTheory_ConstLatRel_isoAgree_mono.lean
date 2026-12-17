-- Prove2me | solution 1 for GlobalTheory.ConstLatRel.isoAgree_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:28.857979+00:00
-- url     : https://prove2.me/submissions/ac8d4e37-43f2-4ac0-a760-59d85a383ce5

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_85.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvaluesStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePower
import Theorems.hex_7c.hex_19.Thm_GlobalTheory_ConstLatRel_w_natCast_le_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLatRel
variable {F : Type} [Field F] [NumberField F]
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {g : ℕ}
namespace GlobalTheory.ConstLatRel
theorem _root_.solution {V : Cover Y} {W : Y.X.Opens} {ι : Type} {U : ι → V.X.Opens}
    {H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField} {T : Y.X → Matrix (Fin g) (Fin g) Y.Fn}
    {J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ} {p k k' : ℕ} (hk : k ≤ k') (h : IsoAgree V W U H T J p k') :
    IsoAgree V W U H T J p k := by
  intro v hv e y hy z yt hz hyt a ha
  have hle : e.w (p : AlgebraicClosure F) ^ k' ≤ e.w (p : AlgebraicClosure F) ^ k :=
    pow_le_pow_of_le_one (e.w.nonneg _) (w_natCast_le_one e p) hk
  obtain ⟨h1, h2⟩ := h v hv e y hy z yt hz hyt a ha
  exact ⟨fun u u' hu hu' => (h1 u u' hu hu').trans hle, fun b hb u hu => (h2 b hb u hu).trans hle⟩
end GlobalTheory.ConstLatRel
