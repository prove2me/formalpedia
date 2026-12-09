-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.RealId.det_real_part_unitary_block_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:01:19.418979+00:00
-- url     : https://prove2.me/submissions/1f9710ad-44bd-4803-b0ea-7670be0dbc1b

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_26.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHeightDeterminantFormula
import Theorems.hex_cf.hex_83.Thm_GlobalTheory_CompanionTheory_MM_RealId_map_adj
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_CompanionTheory_MM_RealId_det_id
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.RealId
namespace GlobalTheory.CompanionTheory.MM.RealId
theorem _root_.solution (D : D7) (n : ℕ) (φ : AE D →+* ℂ) (hconj : ∀ z, φ (cA D z) = conj (φ z))
    (a d : GL (Fin n) (AE D)) (b : hermA D n) (k₃ k₄ : Mx D n n)
    (hl : k₃.map φ * (k₃.map φ)ᴴ + k₄.map φ * (k₄.map φ)ᴴ = 1)
    (h3 : d.1 * k₃ = -1) (h4 : d.1 * k₄ = -(pull a b).1) :
    (1 + (((a⁻¹).1.map φ) * b.1.map φ * ((a⁻¹).1.map φ)ᴴ) * (((a⁻¹).1.map φ) * b.1.map φ * ((a⁻¹).1.map φ)ᴴ)).det.re
      = ‖φ (Matrix.GeneralLinearGroup.det d).1‖ ^ 2 := by
  have hmul : ∀ x y : Mx D n n, (x * y).map φ = x.map φ * y.map φ := fun x y => map_mul φ.mapMatrix x y
  have hneg : ∀ x : Mx D n n, (-x).map φ = -(x.map φ) := fun x => map_neg φ.mapMatrix x
  have hone : (1 : Mx D n n).map φ = 1 := map_one φ.mapMatrix
  have hC : ((pull a b).1).map φ = ((a⁻¹).1.map φ) * b.1.map φ * ((a⁻¹).1.map φ)ᴴ := by
    show ((a⁻¹).1 * b.1 * adj (a⁻¹).1).map φ = _
    rw [hmul, hmul, map_adj D φ hconj]
  have hherm : (((pull a b).1).map φ)ᴴ = ((pull a b).1).map φ := by
    rw [← map_adj D φ hconj]
    exact congrArg (fun M => Matrix.map M φ) (pull a b).2
  have hA : (d.1.map φ) * (k₃.map φ) = -1 := by
    rw [← hmul, h3, hneg, hone]
  have hB : (d.1.map φ) * (k₄.map φ) = -((pull a b).1.map φ) := by
    rw [← hmul, h4, hneg]
  rw [← hC, det_id _ _ _ _ hl hA hB hherm]
  have : (d.1.map φ).det = φ (Matrix.GeneralLinearGroup.det d).1 := (RingHom.map_det φ d.1).symm
  rw [this]
end GlobalTheory.CompanionTheory.MM.RealId
