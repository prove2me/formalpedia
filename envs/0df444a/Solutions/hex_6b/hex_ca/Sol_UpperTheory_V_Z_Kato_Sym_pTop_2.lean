-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.pTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:53:47.508645+00:00
-- url     : https://prove2.me/submissions/74c7044a-965a-424b-9238-500e4f5c6921

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_2c.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_DgPtCgr
import Definitions.hex_03.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PtTop
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Definitions.hex_de.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_EOmZero
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_52.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PowValOne
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_63.hex_32.Thm_GlobalTheory_K4_isPrimitiveRoot_eOm
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_a8.hex_eb.Thm_UpperTheory_V_Z_Kato_Sym_PC_dgPt
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_1d.hex_14.Thm_UpperTheory_V_Z_Kato_Sym_galDg
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
import Theorems.hex_28.hex_35.Thm_UpperTheory_V_Z_Kato_Sym_mvComp
import Theorems.hex_99.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_mvEx
import Theorems.hex_8d.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_ptTop
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
private theorem cyc_one {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {m M' : ℕ} (hm : 0 < m)
    (h : m ∣ M') (s : Ω ≃ₐ[ℚ] Ω) (hs : s ∈ fixMu Ω M') : cyc m s = 1 := by
  have hfix : ∀ z : Ω, z ^ m = 1 → s z = z := by
    intro z hz
    obtain ⟨k, rfl⟩ := h
    exact (mem_fixMu_iff s).1 hs z (by rw [pow_mul, hz, one_pow])
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  · haveI : Fact (1 < m) := ⟨hm1⟩
    have hspec : ∃ y : ZMod m, ∀ z : Ω, z ^ m = 1 → s z = z ^ y.val :=
      ⟨1, fun z hz => by rw [hfix z hz, ZMod.val_one, pow_one]⟩
    have hy : ∀ z : Ω, z ^ m = 1 → s z = z ^ (cyc m s).val := Classical.epsilon_spec hspec
    haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
    have hζ := isPrimitiveRoot_eOm ε hm.ne'
    have h1 := hy _ hζ.pow_eq_one
    rw [hfix _ hζ.pow_eq_one] at h1
    have hv : (cyc m s).val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) hm1 (by rw [pow_one]; exact h1.symm)
    rw [← ZMod.natCast_zmod_val (cyc m s), hv, Nat.cast_one]
  · have hm2 : m = 1 := by omega
    subst hm2
    exact Subsingleton.elim _ _
private theorem pow_val_one {K : Type} [Field K] {m : ℕ} (hm : 0 < m) (f : Kˣ) : ∃ h : Kˣ, f ^ (1 : ZMod m).val = f * h ^ m := by
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · refine ⟨1, ?_⟩
    haveI : Fact (1 < m) := ⟨h1⟩
    simp [ZMod.val_one]
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨f⁻¹, ?_⟩
    rw [show (1 : ZMod 1).val = 0 by decide]
    simp
private theorem key {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {m : ℕ} (hm : 0 < m)
    {τ : X.K ≃+* X.K} {s : Ω ≃ₐ[ℚ] Ω} (hτ : admitted X τ s) (hs : cyc m s = 1) {u v : X.K} (hu : τ u = u) (hv : τ v = v) {P Q : Pt X m}
    (hP : IsPt X m u v P) (hQ : IsPt X m u v Q) {a F F' : X.Kˣ} (ha : Mv X m (RingEquiv.refl _) 1 Q P a)
    (hF : Mv X m τ s Q Q F) (hF' : Mv X m τ s P P F') : ∃ h : X.Kˣ, F * a = unU X τ a * F' * h ^ m := by
  have hadm1 : admitted X (RingEquiv.refl X.K) 1 := (admB Ω ε X).2.2.1
  have hPτ : IsPt X m (τ u) (τ v) P := by rw [hu, hv]; exact hP
  have hQτ : IsPt X m (τ u) (τ v) Q := by rw [hu, hv]; exact hQ
  have c1 := mvComp Ω ε X m hm (RingEquiv.refl X.K) τ 1 s hadm1 hτ u v Q P P hQ hP hPτ a F' ha hF'
  have c2 := mvComp Ω ε X m hm τ (RingEquiv.refl X.K) s 1 hτ hadm1 u v Q Q P hQ hQτ hPτ F a hF ha
  have e1 : (RingEquiv.refl X.K).trans τ = τ := RingEquiv.ext fun _ => rfl
  have e2 : τ.trans (RingEquiv.refl X.K) = τ := RingEquiv.ext fun _ => rfl
  rw [e1, mul_one] at c1
  rw [e2, one_mul] at c2
  have hc1 : cyc m (1 : Ω ≃ₐ[ℚ] Ω) = 1 := ((lgB Ω ε X m hm).2.2.2.2.2.2 1 1).2.1
  obtain ⟨h, hh⟩ := ((mvEx Ω ε X m hm τ s hτ u v Q hQ).2.2.2 P hPτ _ _ c1).1 c2
  rw [hc1, hs] at hh
  have hrefl : unU X (RingEquiv.refl X.K) F = F := Units.ext rfl
  rw [hrefl] at hh
  obtain ⟨h1, hh1⟩ := pow_val_one hm F
  obtain ⟨h2, hh2⟩ := pow_val_one hm (unU X τ a)
  rw [hh1, hh2] at hh
  refine ⟨h2 * h * h1⁻¹, ?_⟩
  rw [mul_pow, mul_pow, inv_pow, ← mul_left_inj (h1 ^ m)]
  calc F * a * h1 ^ m = F * h1 ^ m * a := by rw [mul_right_comm]
    _ = _ := hh
    _ = _ := by rw [mul_right_comm (unU X τ a)]; group
private theorem mem_gamma_of_dvd_of_mem_gamma' {N N' : ℕ} (h : N ∣ N') {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N') : γ ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  have hc := fun (z : ℤ) => map_intCast (ZMod.castHom h (ZMod N)) z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hc, h1, map_one]
  · rw [← hc, h2, map_zero]
  · rw [← hc, h3, map_zero]
  · rw [← hc, h4, map_one]
end

set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution : UpperTheory.V.Z.Kato.Sym.PTop := by
  unfold UpperTheory.V.Z.Kato.Sym.PTop
  intro Ω _ _ _ ε X l n c d k M M' hl hc hd hc6 hd6 hLv hk hM' hkM hlM t w ht hw x y hxy x' y' hx' hy'
  have hm : 0 < l ^ n := pow_pos hl.pos n
  obtain ⟨hM, hcM, hdM⟩ := hLv
  have hMM' : M ∣ M' := (Dvd.intro_left k rfl).trans hkM
  have hadm := admB Ω ε X
  obtain ⟨hx0, hy0, -, -⟩ := (rowB Ω M hM).2.1 x y hxy
  obtain ⟨hUx, hslx, hgalx, hsix⟩ := sgB Ω ε X c M hc hc6 hM hcM x hx0
  obtain ⟨hUy, hsly, hgaly, hsiy⟩ := sgB Ω ε X d M hd hd6 hM hdM y hy0
  obtain ⟨hgd1, hgd2, hgd3⟩ := galDg Ω ε X k hk
  obtain ⟨Q, hQ⟩ := PC.dgPt Ω ε X (l ^ n) c d k M hm hc hd hc6 hd6 ⟨hM, hcM, hdM⟩ hk t w ht hw
  obtain ⟨hQxy, hQgal, hQsl⟩ := hQ x y hxy
  have hfixU : ∀ s ∈ fixMu Ω M', ∀ z : Row M, gr M s z = z := by
    intro s hs z
    change ![z 0, cyc M s * z 1] = z
    rw [cyc_one X hM hMM' s hs, one_mul]
    funext i
    fin_cases i <;> rfl
  have hmemF : ∀ f : X.K, (∀ γ ∈ CongruenceSubgroup.Gamma M', X.sl (ofSL γ) f = f) →
      (∀ s ∈ fixMu Ω M', X.gal s f = f) → f ∈ topF X M' := by
    intro f h1 h2
    refine Subfield.mem_inf.2 ⟨(mem_lev_iff X _ f).2 h1, ?_⟩
    simp only [Subfield.mem_iInf]
    intro s hs
    exact h2 s hs
  have hgu : ∀ s ∈ fixMu Ω M', X.gal s (X.sl (dg k) (sg X c M x)) = X.sl (dg k) (sg X c M x) := by
    intro s hs
    rw [hgd1 s, hgalx s, hfixU s hs x]
  have hgv : ∀ s ∈ fixMu Ω M', X.gal s (X.sl (dg k) (sg X d M y)) = X.sl (dg k) (sg X d M y) := by
    intro s hs
    rw [hgd1 s, hgaly s, hfixU s hs y]
  have hslu : ∀ γ ∈ CongruenceSubgroup.Gamma M',
      X.sl (ofSL γ) (X.sl (dg k) (sg X c M x)) = X.sl (dg k) (sg X c M x) := by
    intro γ hγ
    obtain ⟨γ', hγ', hcomm⟩ := hgd3 M γ (mem_gamma_of_dvd_of_mem_gamma' hkM hγ)
    rw [hgd2 γ γ' hcomm, hslx, (rowB Ω M hM).2.2.1 γ' x hγ']
  have hslv : ∀ γ ∈ CongruenceSubgroup.Gamma M',
      X.sl (ofSL γ) (X.sl (dg k) (sg X d M y)) = X.sl (dg k) (sg X d M y) := by
    intro γ hγ
    obtain ⟨γ', hγ', hcomm⟩ := hgd3 M γ (mem_gamma_of_dvd_of_mem_gamma' hkM hγ)
    rw [hgd2 γ γ' hcomm, hsly, (rowB Ω M hM).2.2.1 γ' y hγ']
  have hIu : IsU X (X.sl (dg k) (sg X c M x)) :=
    (hadm.2.2.2.2.2.1 _ _ (hadm.1 (dg k))).1 _ hUx
  have hIv : IsU X (X.sl (dg k) (sg X d M y)) :=
    (hadm.2.2.2.2.2.1 _ _ (hadm.1 (dg k))).1 _ hUy
  obtain ⟨P, hP, hPγ, hPs⟩ := ptTop Ω ε X l n M' hl hM' hlM _ _ hIu hIv
    (hmemF _ hslu hgu) (hmemF _ hslv hgv)
  obtain ⟨a, haU, ha⟩ :=
    (mvEx Ω ε X (l ^ n) hm (RingEquiv.refl X.K) 1 hadm.2.2.1 _ _ (Q x y) hQxy).1 P hP
  rw [hsix x' hx', hsiy y' hy']
  refine ⟨a, haU, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨γ', hγ', hcomm⟩ := hgd3 M γ (mem_gamma_of_dvd_of_mem_gamma' hkM hγ)
    have hF := hQsl γ γ' hcomm
    rw [(rowB Ω M hM).2.2.1 γ' x hγ', (rowB Ω M hM).2.2.1 γ' y hγ'] at hF
    obtain ⟨h, hh⟩ := key X hm (hadm.1 (ofSL γ)) ((lgB Ω ε X (l ^ n) hm).2.2.2.2.2.2 1 1).2.1
      (hslu γ hγ) (hslv γ hγ) hP hQxy ha hF (hPγ γ hγ)
    rw [one_mul, mul_one] at hh
    refine ⟨h⁻¹, ?_⟩
    change unU X (slR X (ofSL γ)) a = a * h⁻¹ ^ (l ^ n)
    rw [inv_pow]
    exact eq_mul_inv_of_mul_eq hh.symm
  · intro s hs
    have hs' : s⁻¹ ∈ fixMu Ω M' := inv_mem hs
    have hF := hQgal s
    rw [hfixU _ hs' x, hfixU _ hs' y] at hF
    obtain ⟨f, hf, hf'⟩ := hPs s hs
    obtain ⟨h, hh⟩ := key X hm (hadm.2.1 s) (cyc_one X hm hlM s hs) (hgu s hs) (hgv s hs)
      hP hQxy ha hF hf'
    refine ⟨h, ?_⟩
    have hh' := congrArg (fun z : X.Kˣ => (z : X.K)) hh
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hh'
    change X.sl (dg k) (w s x y : X.K) * (a : X.K) = X.gal s (a : X.K) * (f : X.K) * (h : X.K) ^ (l ^ n) at hh'
    change X.sl (dg k) (w s x y : X.K) =
      wGen X M' l n (X.sl (dg k) (sg X c M x)) (X.sl (dg k) (sg X d M y)) s *
        (X.gal s (a : X.K) / (a : X.K)) * (h : X.K) ^ (l ^ n)
    rw [← hf]
    have ha0 : (a : X.K) ≠ 0 := a.ne_zero
    field_simp
    linear_combination hh'
end UpperTheory.V.Z.Kato.Sym
