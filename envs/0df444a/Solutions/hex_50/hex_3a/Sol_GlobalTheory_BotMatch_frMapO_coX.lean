-- Prove2me | solution 1 for GlobalTheory.BotMatch.frMapO_coX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:54.459653+00:00
-- url     : https://prove2.me/submissions/ff310100-1b94-4c23-aff0-260c41fcfa70

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChange
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotCoord
import Theorems.hex_e5.hex_9e.Thm_GlobalTheory_BotMatch_coord_fst
import Theorems.hex_a3.hex_70.Thm_GlobalTheory_BotMatch_piW_incA
import Theorems.hex_54.hex_a9.Thm_GlobalTheory_BotMatch_gram_inv_map
import Theorems.hex_e3.hex_47.Thm_GlobalTheory_BotMatch_evW_toEAf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
variable {D : D7} {v : Pl D.host.F} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
namespace GlobalTheory.BotMatch
theorem _root_.solution (S X : HSp D) {k : ℕ} (e : Fin k ≃ Fin X.rank) (βS : GL (Fin S.rank) (Lev.EAf D))
    (βX : GL (Fin X.rank) (Lev.EAf D)) (b : GL (Fin S.rank) (Fv D.host.F v)) (c : GL (Fin k) (Fv D.host.F v)) (x : WO S X) :
    ((βS.val.map (evW τ))ᵀ * (S.gram.map τ)ᵀ * b.val) * ((b⁻¹).val * (GlobalTheory.TripleRead.ptO S.gram e x).map (piW τ) * (c⁻¹).valᵀ) *
      ((((βX⁻¹).val.map (evW τ)).submatrix e e) * c.val)ᵀ = (((frMapO S X βS βX x).map (evW τ))ᵀ).submatrix id e := by
  have h1 : (GlobalTheory.TripleRead.ptO S.gram e x).map (piW τ) = (x.map (piW τ) * (S.gram⁻¹).map τ)ᵀ.submatrix id e := by
    have : (S.gram⁻¹).map τ = (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM S.gram⁻¹).map (piW τ) := Matrix.ext fun _ _ => (piW_incA τ _).symm
    rw [this, ← Matrix.map_mul]
    rfl
  have h2 : (frMapO S X βS βX x).map (evW τ) = (βX⁻¹).val.map (evW τ) * x.map (piW τ) * βS.val.map (evW τ) := by
    have : x.map (piW τ) = (x.map (toEAf D)).map (evW τ) := Matrix.ext fun _ _ => (evW_toEAf τ _).symm
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [h1, h2]
  exact coord_fst e _ (gram_inv_map τ S) _ b.mul_inv c.mul_inv _
end GlobalTheory.BotMatch
