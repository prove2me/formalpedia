-- Prove2me | solution 1 for GlobalTheory.VdmPolar.polar_vdmPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:10:14.1934+00:00
-- url     : https://prove2.me/submissions/b641aef0-54d4-4d5a-98f5-243e1dfafa33

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivativeStatement
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetric
import Theorems.hex_0c.hex_b3.Thm_GlobalTheory_VdmPolar_key
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_VdmPolar_L_eq
import Theorems.hex_e7.hex_0e.Thm_GlobalTheory_VdmPolar_lhs_expand
import Theorems.hex_54.hex_2f.Thm_GlobalTheory_VdmPolar_rhs_one
import Theorems.hex_e6.hex_5a.Thm_GlobalTheory_VdmPolar_rhs_perm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_7a.hex_91.Thm_GlobalTheory_T_vandermonde_second_derivative
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
namespace GlobalTheory.VdmPolar
theorem _root_.solution : ∀ r e : ℕ, ∃ κ : ℝ, ∀ D : ℕ, D = e + 2 + Fintype.card (Low r) → ∀ (I : Type) [Fintype I] (c : I → ℝ) (m : I → Option (Fin r) → ℤ), ∑ j, c j • lin (fun o => (m j o : ℝ)) ^ D = vdmPol r e → ∀ v : Fin (e + 2) → Option (Fin r) → ℂ, ∑ j, (c j : ℂ) * (D.factorial * ((∏ k, ∑ o, (m j o : ℂ) * v k o) * ∏ s : Low r, ((m j (some s.1.1) : ℂ) - m j (some s.1.2)))) = κ * ∑ t : Equiv.Perm (Fin (e + 2)), (((r : ℂ) + 1) * ∑ i, v (t 0) (some i) * v (t 1) (some i) - (∑ i, v (t 0) (some i)) * ∑ i, v (t 1) (some i)) * ∏ p : Fin e, v (t p.succ.succ) none := by
  intro r e
  obtain ⟨κ₀, hκ⟩ := GlobalTheory.T.vandermonde_second_derivative r
  refine ⟨κ₀ / (2 * r.factorial), ?_⟩
  intro D hD I _ c m h v
  have hκ' : ∀ a b : Fin r, apolar (pTwo r * vdmW r) (X (some a) * (X (some b) * vdmW r)) =
      κ₀ * ((if a = b then (r : ℝ) + 1 else 0) - 1) := hκ
  have hr : ∀ t : Equiv.Perm (Fin (e + 2)), (((r : ℂ) + 1) * ∑ i, v (t 0) (some i) * v (t 1) (some i) -
      (∑ i, v (t 0) (some i)) * ∑ i, v (t 1) (some i)) * ∏ p : Fin e, v (t p.succ.succ) none =
      ∑ f : Fin (e + 2) → Option (Fin r), (∏ k, v k (f k)) * (rId r e (f ∘ t) : ℂ) :=
    fun t => (rhs_one r e (fun k => v (t k))).trans (rhs_perm r e t v)
  rw [lhs_expand, Finset.sum_congr rfl fun t _ => hr t, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [L_eq r e D hD c m h f, key r e κ₀ hκ' f, ← Finset.mul_sum]
  push_cast
  ring
end GlobalTheory.VdmPolar
