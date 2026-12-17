-- Prove2me | solution 1 for GlobalTheory.RootPotential.re_gradedGram_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:22:49.820536+00:00
-- url     : https://prove2.me/submissions/a0612cf7-da2c-49e7-a2ae-23f0fadba475

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_8f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverseStatement
import Definitions.hex_84.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdapted
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_HermFrame_det_firstGram_succ
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RootPotential
open GlobalTheory.GradedNorm GlobalTheory.HermFrame
namespace GlobalTheory.RootPotential
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (i : Fin m) :
    (gradedGram Mᵀ i () ()).re = grSq M i := by
  have e1 : (firstGram (k := i + 1) i.2 Mᵀ).det = ReciprocityTheory.ChartRestriction.G.FD.lminor M i.succ := by
    rw [firstGram, ← transpose_submatrix, det_transpose]; rfl
  have e0 : (firstGram i.2.le Mᵀ).det = ReciprocityTheory.ChartRestriction.G.FD.lminor M i.castSucc := by
    rw [firstGram, ← transpose_submatrix, det_transpose]; rfl
  have h0 : ReciprocityTheory.ChartRestriction.G.FD.lminor M i.castSucc ≠ 0 := (lminor_pos hM _).ne'
  have h := det_firstGram_succ Mᵀ i (by rw [e0]; exact Ne.isUnit h0)
  rw [e1, e0] at h
  rw [grSq, h, mul_div_cancel_left₀ _ h0]
end GlobalTheory.RootPotential
