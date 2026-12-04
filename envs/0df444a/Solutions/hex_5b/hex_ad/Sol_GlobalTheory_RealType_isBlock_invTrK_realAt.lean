-- Prove2me | solution 1 for GlobalTheory.RealType.isBlock_invTrK_realAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:39:30.747277+00:00
-- url     : https://prove2.me/submissions/5320ad21-e2e6-4cf6-a194-ac7a86f4e8fa

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_16.hex_63.Thm_GlobalTheory_RealType_unitaryEmbedding_mul
import Theorems.hex_9d.hex_80.Thm_GlobalTheory_RealType_isBlock_realAt
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {U : Set T} {θ : InfFam D} (hθ : IsInfFam θ) (N : Std G U)
include hθ
namespace GlobalTheory.RealType
theorem _root_.solution (h : GA D (G.V (.grid D.R.m D.R.m))) (τ : D.what₂.Tau) :
    GlobalTheory.BranchFormula.IsBlock G.sp.topDec.rank.symm (invTrK (realAt θ N (.top D.R.m) (stabilizerEmbedding G.sp.topDec h)) τ).1
      (invTrK (realAt θ N (.grid D.R.m D.R.m) h) τ).1 1 := by
  have e : stabilizerEmbedding G.sp.topDec h⁻¹ = (stabilizerEmbedding G.sp.topDec h)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← unitaryEmbedding_mul, inv_mul_cancel]
    exact mul_left_cancel (a := stabilizerEmbedding G.sp.topDec 1) (by rw [← unitaryEmbedding_mul, mul_one, mul_one])
  have := (isBlock_realAt hθ N h⁻¹ τ).transpose
  rw [e, map_inv, map_inv] at this
  exact this
end GlobalTheory.RealType
