-- Prove2me | solution 1 for GlobalTheory.Mean4O.HessInd.hessRel_of_induces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:48:24.167996+00:00
-- url     : https://prove2.me/submissions/d03db5d4-7aa7-41fe-a13f-f072c08c3a01

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Definitions.hex_52.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtension
import Definitions.hex_95.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetric
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_Mean4O_HessInd_hess_eq_of_log
import Theorems.hex_7c.hex_89.Thm_GlobalTheory_Mean4O_HessInd_weight_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_da.hex_c6.Thm_GlobalTheory_CubicUnit_ev_mul
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_da.hex_59.Thm_GlobalTheory_FormPoly_ev_mul
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_96.hex_7f.Thm_GlobalTheory_FormalLog_ev_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_91.Thm_GlobalTheory_GenericFibreInt_exists_nat_mul_eq_app
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_KS_Exist_ev_eq
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_45.hex_de.Thm_GlobalTheory_KeyNormalForm_weight_eq
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_89.hex_43.Thm_GlobalTheory_Mean4O_Cover_isDown_continuous_surjective
import Theorems.hex_4f.hex_e8.Thm_GlobalTheory_PolyNorm_ev_mul
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_PsiScalUnit_ev_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3b.hex_8b.Thm_GlobalTheory_TorusConst_ev_eq
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_UT_PhiOrder_weight_eq
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.HessInd
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {V : Cover Y}
namespace GlobalTheory.Mean4O.HessInd
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (V : Cover Y) (e : ℕ)
    (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)),
    V.IsDown I ε π → ∀ (A : Adl C Y) (L : HermLB V.p) (k : ℕ) (Q : M.Pot), V.Induces A L k →
    (∀ a, IsPot (I.pt a) (A.m (I.ε a)) (Q a) ∧ ReciprocityTheory.AnForm.M.IsPotential (M.A a) (Q a)) →
    HessRel ε π L fun a => (Q a).rsmul k := by
  intro F _ _ C Y V e M I ε π hD A L k Q hI hQ σ c y hy i hi
  obtain ⟨r, -, h₁, h₂, -⟩ := hI
  have hcont := (Cover.isDown_continuous_surjective F Y V e M I ε π hD σ).1
  obtain ⟨hσ, hw⟩ := hD σ
  choose w hwj hwπ using hw
  let z : CxPts V.p σ → CxPts (V.π ≫ Y.str) (I.ε (ε σ)) := fun a =>
    ⟨w a, by rw [← Category.assoc, hwπ]; exact (I.pt _ (π σ a)).2⟩
  obtain ⟨f, hf⟩ := (hQ (ε σ)).1 (π σ y)
  have key := fun a (ha : a ∈ ptsIn V.p σ (L.B.U i)) (hb : π σ a ∈ (Q (ε σ)).U (π σ y)) =>
    weight_eq h₁ h₂ hσ (z a) (I.pt _ (π σ a)) a i (hwπ a).symm (hwj a).symm ha (hf _ hb).1 (hf _ hb).2.1
  have hyQ := (Q (ε σ)).mem_U (π σ y)
  obtain ⟨W, hW, g, hg⟩ := (key y hi hyQ).1.regAt.exists_fnOf
  obtain ⟨W', hle, hy', n, g', hn, hg'⟩ := GenericFibreInt.exists_nat_mul_eq_app F V.X V.G V.p _ V.j V.pb W _ hW
    Unit fun _ => g
  have hmem (a : CxPts V.p σ) : a ∈ ptsIn V.p σ W' ↔ z a ∈ ptsIn _ _ (V.j ⁻¹ᵁ W') := by
    rw [mem_ptsIn, mem_ptsIn, ← hwj a]
    rfl
  have hval (a : CxPts V.p σ) (ha : a ∈ ptsIn V.p σ W') : ev V.p σ W' (g' ()) a =
      n * ratVal (V.φ f ^ k * (r (fun _ => i) : V.G.functionField)) (z a) := by
    have hz := (hmem a).1 ha
    have e₁ : ev V.p σ W' (g' ()) a = ev _ _ (V.j ⁻¹ᵁ W') (V.j.app W' (g' ())) (z a) := by
      refine Eq.trans ?_ (Points.valR_comp (w a) V.j W' (g' ()))
      rw [hwj a]
      rfl
    rw [e₁, ← hg' (), ev_mul, ev_res hle hz, ← hg, ratVal_fnOf (ptsIn_mono hle hz), ev_eq hz, map_natCast]
  have hyW := (hmem y).2 (mem_ptsIn.2 hy')
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine hess_eq_of_log (L.cInf σ) c hy hi (g' ()) hyW ?_
    (u := fun a => 2 * (k * (Q (ε σ)).φ (π σ y) (π σ a)))
    (Real.log (‖(n : ℂ)‖ ^ 2) - k * (2 * (A.n : ℕ) * A.ci (InfinitePlace.mk (I.ε (ε σ))))) ?_
  · rw [hval y hyW]
    exact mul_ne_zero hn' (ratVal_ne_zero (key y hi hyQ).1)
  · filter_upwards [(isOpen_ptsIn _).mem_nhds hi, (isOpen_ptsIn _).mem_nhds hyW,
      (((Q (ε σ)).isOpen_U _).preimage hcont).mem_nhds hyQ] with a ha ha' hb
    obtain ⟨k₁, k₂⟩ := key a ha hb
    rw [(hf _ hb).2.2, k₂, hval a ha', norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hn'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (ratVal_ne_zero k₁)))]
    ring
end GlobalTheory.Mean4O.HessInd
