-- Prove2me | solution 1 for GlobalTheory.FlagCls.BaseChange.lieMat_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:47.346573+00:00
-- url     : https://prove2.me/submissions/5632421e-154e-4392-87da-e92d6e21ff78

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_99.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangularStatement
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleRankDualStatement
import Definitions.hex_22.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyDual
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_FlagBundle_Mat_mul_inv_rev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.BaseChange
namespace GlobalTheory.FlagCls.BaseChange
theorem _root_.solution (dual : Bool) {r : ℕ} {K K' : Type} [CommRing K] [CommRing K'] (ψ : K →+* K')
    {d : Matrix (Fin r) (Fin r) K} (hd : IsUnit d.det) {C : Matrix (Fin r) (Fin r) K'} (hC : IsUnit C.det)
    (hC' : ∀ i j, i < j → C i j = 0) :
    ∃ T : Matrix (Fin r) (Fin r) K', IsUnit T.det ∧ (∀ i j, i < j → T i j = 0) ∧
      lieMat dual (C * d.map ψ) = T * (lieMat dual d).map ψ := by
  cases dual
  · exact ⟨C, hC, hC', rfl⟩
  · have := C.invertibleOfIsUnitDet hC
    have hb : C.BlockTriangular OrderDual.toDual := fun a b hab => hC' a b hab
    have hi := Matrix.blockTriangular_inv_of_blockTriangular hb
    have hm : (d.map ψ)⁻¹ = d⁻¹.map ψ := Matrix.inv_eq_right_inv (by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)])
    refine ⟨(Matrix.transpose C⁻¹).submatrix Fin.revPerm Fin.revPerm, ?_, fun i j hij => ?_, ?_⟩
    · rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
      exact Matrix.isUnit_nonsing_inv_det C hC
    · exact hi (show OrderDual.toDual (Fin.rev i) < OrderDual.toDual (Fin.rev j) from Fin.rev_lt_rev.2 hij)
    · show (Matrix.transpose (C * d.map ψ)⁻¹).submatrix Fin.rev id = _
      rw [Matrix.mul_inv_rev, Matrix.transpose_mul, hm]
      exact Matrix.submatrix_mul _ _ _ Fin.rev _ Fin.revPerm.bijective
end GlobalTheory.FlagCls.BaseChange
