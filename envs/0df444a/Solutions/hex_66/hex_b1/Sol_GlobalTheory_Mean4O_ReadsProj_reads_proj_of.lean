-- Prove2me | solution 1 for GlobalTheory.Mean4O.ReadsProj.reads_proj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:14.196549+00:00
-- url     : https://prove2.me/submissions/34cad322-41a6-42a1-87fc-8ccfb0d198f7

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Theorems.hex_02.hex_95.Thm_GlobalTheory_Mean4O_ReadsProj_om_sameForm
import Theorems.hex_33.hex_7d.Thm_GlobalTheory_Mean4O_ReadsProj_man_int
import Theorems.hex_ab.hex_e9.Thm_GlobalTheory_Mean4O_ReadsProj_smooth_iff
import Theorems.hex_23.hex_71.Thm_GlobalTheory_Mean4O_ReadsProj_chernOn
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_2c.hex_52.Thm_GlobalTheory_IsAlgAtlas_smooth_iff
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_LeviOnly_mInt_eq_of_leviEq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_62.hex_33.Thm_GlobalTheory_Mean4O_InhabCalc_int_Om_pos
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_SameForm_mInt_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.ReadsProj
open ProjSpace
variable (N : ℕ)
namespace GlobalTheory.Mean4O.ReadsProj
theorem _root_.solution (N : ℕ) (H : (calc₀ N).ChernOn (fun _ => 0) (pts N) 1 (fun _ : Unit => hermitianTwistingSheaf ℤ N) (cls₀ N) →
      ∃ (K : Calc (man N)) (v : Unit → K.V),
        (∀ i σ, LeviEq ((man N).A σ) (K.c1 (v i) σ) ((calc₀ N).c1 (cls₀ N i) σ)) ∧
        K.ChernOn (fun _ => 0) (pts N) 1 (fun _ : Unit => hermitianTwistingSheaf ℤ N) v ∧
        @Calc.NumOn N (man N) ℤ _ _ (PSpace.str ℤ N) K (fun _ => 0) (pts N) 1 Unit _ (fun _ => hermitianTwistingSheaf ℤ N) v
          (isArithVar_int N).isIntegral) :
    ∃ (M : Man N) (K : Calc M) (ε : (ℤ →+* ℂ) → Fin (M.n + 1))
    (π : ∀ σ, CxPts (PSpace.str ℤ N) σ → M.X (ε σ)) (v : Unit → K.V), (∀ σ, Function.Injective (π σ)) ∧
    0 < M.int (fun _ => K.c1 (v ())) (fun _ _ => 1) ∧
    @Calc.Reads N M ℤ _ _ (PSpace.str ℤ N) K ε π 1 Unit _ (fun _ => GlobalTheory.ProjSpace.hermitianTwistingSheaf ℤ N) v
      (GlobalTheory.ProjSpace.isArithVar_int N).isIntegral := by
  obtain ⟨K, v, h₁, h₂, h₃⟩ := H (chernOn N)
  refine ⟨man N, K, fun _ => 0, pts N, v, fun σ => ?_, ?_, isArithVar_int N, one_pos, fun σ => ?_,
    fun j => ⟨σ₀, Subsingleton.elim (α := Fin 1) _ _⟩, fun u hu σ => ?_, h₂, h₃⟩
  · obtain rfl : σ = σ₀ := Subsingleton.elim _ _
    exact Function.injective_id
  · refine lt_of_lt_of_eq (InhabCalc.int_Om_pos (man N) ⟨0, inferInstance⟩) ?_
    rw [man_int, man_int]
    refine (SameForm.mInt_eq (fun _ => om_sameForm N) _).trans (Eq.symm ?_)
    refine (LeviOnly.mInt_eq_of_leviEq N ((man N).X 0) ((man N).A 0) _ _ _ (fun _ => K.firstChern_isPotential _ 0)
      (fun _ => (calc₀ N).firstChern_isPotential (cls₀ N ()) 0) (fun _ => h₁ () 0)).1.trans ?_
    exact InhabCalc.mInt_congr_φ _ (fun _ => InhabCalc.first_chern_class_potential (man N) _ (fun _ _ => fs_pot N) () 0) _
  · obtain rfl : σ = σ₀ := Subsingleton.elim _ _
    exact ⟨continuous_id, Function.surjective_id⟩
  · obtain rfl : σ = σ₀ := Subsingleton.elim _ _
    exact (smooth_iff N _).1 (hu 0)
end GlobalTheory.Mean4O.ReadsProj
