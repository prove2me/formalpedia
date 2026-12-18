-- Prove2me | solution 1 for GlobalTheory.TriFrame.exists_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:45:21.125134+00:00
-- url     : https://prove2.me/submissions/32558c79-9cfe-4cec-9aca-4165fa521c18

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivSymmPair
import Definitions.hex_41.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePointsStatement
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnitStatement
import Definitions.hex_e1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularMatrixChainPointsStatement
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularReversedChainPointsStatement
import Definitions.hex_5b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistPullback
import Theorems.hex_fa.hex_41.Thm_GlobalTheory_TriFrame_valF_pullFn
import Theorems.hex_18.hex_52.Thm_GlobalTheory_TriFrame_exists_frame_le
import Theorems.hex_ca.hex_53.Thm_GlobalTheory_TriFrame_exists_special
import Theorems.hex_e3.hex_1e.Thm_GlobalTheory_TriFrame_norm_mul_matNorm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_25.hex_13.Thm_GlobalTheory_FlagChain_Same_le
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_bc.hex_df.Thm_GlobalTheory_ShFam_Pad_GenId_exists_special
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_66.hex_84.Thm_GlobalTheory_T_matrix_integrality_from_complete_points
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.VB GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull GlobalTheory.FieldPtGlue GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TriFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
variable [IsDiscreteValuationRing (Z.i.c.V W)] {B : Vert.Model (Z.i.c.V W)} (hB : GlobalTheory.IsNormalScheme B.X) {h : B.X ⟶ Z.X}
  {r : ℕ} {x : Fin r → Letter Dw} {b : Bool} {F : B.X.Modules} {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)}
  {st : Fin r → ((E →+* ℂ) × ℕ) ⊕ ℕ} (M : ∀ i, LineModel Z b (st i) (x i)) {a : Fin Z.m}
  (ha : genericPoint B.X ∈ h ⁻¹ᵁ (Z.U a).1) (hvb : IsVB F r)
include hB ha hvb
namespace GlobalTheory.TriFrame
theorem _root_.solution {d : Bool} (hF : IsLat Z h x d b F s) (σ : Fin r ≃ Fin r)
    (hN : StepNorms Dw p (fun i => st (σ i)) fun i => x (σ i)) (q : B.X) :
    ∃ (V V' : B.X.Opens) (hV : V' ≤ V) (e : Fin r → Γ(F, V)) (he : VB.IsFrame e) (k : ∀ i, Fin (M i).L.n)
      (hk : ∀ i, V' ≤ h ⁻¹ᵁ (M i).L.U (k i)) (P : GL (Fin r) Γ(B.X, V')), q ∈ V' ∧
      (∀ l j, j < l → ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ h ⁻¹ᵁ (Z.U a).1 ≤ V')) *
        (Matrix.of fun l j => coef d he (hF.frame a) l (σ j)).map (resG B.X (inf_le_inf_right _ hV))) l j = 0) ∧
      ∀ j, ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ h ⁻¹ᵁ (Z.U a).1 ≤ V')) *
        (Matrix.of fun l j => coef d he (hF.frame a) l (σ j)).map (resG B.X (inf_le_inf_right _ hV))) j j *
          resG B.X (le_inf inf_le_right (inf_le_left.trans (hk (σ j))))
            (pullFn h (Z.U a).1 (M (σ j)).L ((M (σ j)).r a) (k (σ j))) = 1 := by
  refine (exists_special q).elim fun q₀ ⟨hq, hq₀⟩ => ?_
  have hk : ∃ k : ∀ i, Fin (M i).L.n, ∀ i, q₀ ∈ h ⁻¹ᵁ (M i).L.U (k i) :=
    Classical.skolem.1 fun i => LB.mem_of_cover (M i).L.isLB (h q₀)
  refine hk.elim fun k hk => ?_
  refine (exists_frame_le hvb hk).elim fun V ⟨e, he, hqV, hVk⟩ => ?_
  have := Fact.mk hp
  have := charP_residueField_of_mem_nonunits Z.i.c hp hW
  have c₁ : (p : Z.i.c.V W) ∈ maximalIdeal (Z.i.c.V W) := natCast_mem_maximalIdeal _ p
  have c₂ : Cardinal.mk (Z.i.c.V W) ≤ Cardinal.continuum :=
    (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_subtype_le _).trans Cardinal.mk_complex.le)
  have key := GlobalTheory.T.matrix_integrality_from_complete_points p hp (Z.i.c.V W) c₁ c₂ B hB (h ⁻¹ᵁ (Z.U a).1) V q₀ ha hqV hq₀ r
    (Matrix.of fun l j => coef d he (hF.frame a) l (σ j))
    fun j => resG B.X (le_inf inf_le_right (inf_le_left.trans (hVk (σ j))))
      (pullFn h (Z.U a).1 (M (σ j)).L ((M (σ j)).r a) (k (σ j)))
  refine (key fun C w hw hw' i => ?_).elim fun V' ⟨hV, P, h₁, h₂, h₃⟩ =>
    ⟨V, V', hV, e, he, k, fun i => hV.trans (hVk i), P, hq.mem_open V'.isOpen h₁, h₂, fun j => ?_⟩
  · have hw₁ : ⊤ ≤ (spMap (intO ↥C.S).subtype ≫ w) ⁻¹ᵁ (V ⊓ h ⁻¹ᵁ (Z.U a).1) :=
      fun q hq => ⟨hw (Set.mem_univ (spMap (intO ↥C.S).subtype q)), hw' hq⟩
    have e₁ := valF_pullFn h ((M (σ i)).r a) (k (σ i)) (le_inf inf_le_right (inf_le_left.trans (hVk (σ i)))) hw₁
    have e₂ := norm_mul_matNorm hp hW hF M σ hN a he C w hw hw' i _ (hVk _)
    rw [← e₁] at e₂
    exact e₂
  · have h₄ := h₃ j
    rw [LB.resG_resG] at h₄
    exact h₄
end GlobalTheory.TriFrame
