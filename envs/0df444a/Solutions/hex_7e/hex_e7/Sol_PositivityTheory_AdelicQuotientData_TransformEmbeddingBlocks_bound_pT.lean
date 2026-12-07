-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.bound_pT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:59:40.951382+00:00
-- url     : https://prove2.me/submissions/780eac43-3a35-4b5a-b980-d902e328c9e0

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_4a.hex_bf.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_uu_one
import Theorems.hex_67.hex_80.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_uu_mul
import Theorems.hex_ca.hex_a4.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_uu_blkU
import Theorems.hex_1a.hex_84.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_norm_colT_le
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {a : ℕ} (j : ℕ) (x : GA E a) (B : ℝ) (d : ℕ) :
    ∀ f : GA E a → ℂ, (∀ u, UU j u → ‖f (u * x)‖ ≤ B) → ∀ u, UU j u → ‖pT ψ j d f (u * x)‖ ≤ B := by
  induction d with
  | zero => exact fun f hf => hf
  | succ d ih =>
    intro f hf
    refine ih _ fun u hu => ?_
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf 1 (uu_one j))
    refine norm_colT_le hψ _ _ _ hB fun y => ?_
    rw [← mul_assoc]
    exact hf _ (uu_mul (uu_blkU (by omega) y) hu)
end PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
