-- Prove2me | solution 1 for GlobalTheory.IntegralFractionLift.exists_correction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:19:46.809652+00:00
-- url     : https://prove2.me/submissions/6c141b51-f4bd-4b8d-9f51-ce15c5935eaa

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
import Theorems.hex_0d.hex_76.Thm_GlobalTheory_IntegralFractionLift_isIntegral_map
import Theorems.hex_59.hex_87.Thm_GlobalTheory_IntegralFractionLift_mem_centre
import Theorems.hex_53.hex_4c.Thm_GlobalTheory_IntegralFractionLift_centre_isPrime
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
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
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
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
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.IntegralFractionLift
theorem _root_.solution [IsGalois L Ω] (s : Ω ≃+* Ω) (t : L ≃+* L)
    (hst : ∀ y, s (algebraMap L Ω y) = algebraMap L Ω (t y))
    (ht : ∀ y, t y ∈ below L V ↔ y ∈ below L V)
    (ht1 : ∀ y ∈ below L V, V.valuation (algebraMap L Ω (t y - y)) < 1) :
    ∃ g : Ω ≃ₐ[L] Ω, ∀ b : Ω, IsIntegral (below L V) b → V.valuation (g (s b) - b) < 1 := by
  let W := below L V
  let B := integralClosure W Ω
  let G := Ω ≃ₐ[L] Ω
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have h := stabilizer_isOpen_of_isIntegral (K := L) (L := Ω) (b : Ω)
    convert h using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  haveI : Algebra.IsInvariant W B G := ⟨fun b hb => by
    have h1 : (b : Ω) ∈ (⊥ : IntermediateField L Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      exact fun g => congrArg Subtype.val (hb g)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 h1
    exact ⟨⟨y, by
      change algebraMap L Ω y ∈ V
      rw [hy]
      exact mem_of_isIntegral V b.2⟩, Subtype.ext hy⟩⟩
  have hst' : ∀ y, s.symm (algebraMap L Ω y) = algebraMap L Ω (t.symm y) := fun y => by
    rw [RingEquiv.symm_apply_eq, hst, RingEquiv.apply_symm_apply]
  let φ : B ≃+* B :=
    { toFun := fun b => ⟨s b, isIntegral_map V (s : Ω →+* Ω) (t : L →+* L) hst (fun y hy => (ht y).2 hy) b.2⟩
      invFun := fun b => ⟨s.symm b, isIntegral_map V (s.symm : Ω →+* Ω) (t.symm : L →+* L) hst'
        (fun y hy => (ht _).1 (by simpa using hy)) b.2⟩
      left_inv := fun b => Subtype.ext (s.symm_apply_apply _)
      right_inv := fun b => Subtype.ext (s.apply_symm_apply _)
      map_mul' := fun a b => Subtype.ext (map_mul s _ _)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  let P : Ideal B := centre L V
  haveI : P.IsPrime := centre_isPrime V
  have hφ : ∀ a : W, φ (algebraMap W B a) - algebraMap W B a ∈ P := fun a => by
    rw [mem_centre]
    have := ht1 a a.2
    rw [map_sub, ← hst] at this
    exact this
  have hφW : ∀ a : W, ∃ a' : W, φ (algebraMap W B a') = algebraMap W B a := fun a =>
    ⟨⟨t.symm a, (ht _).1 (by simp)⟩, Subtype.ext (by
      change s (algebraMap L Ω (t.symm a)) = algebraMap L Ω a
      rw [hst, RingEquiv.apply_symm_apply])⟩
  let Q : Ideal B := P.map φ
  haveI : Q.IsPrime := Ideal.map_isPrime_of_equiv φ
  have hQ : ∀ b, φ b ∈ Q ↔ b ∈ P := fun b => Ideal.apply_mem_of_equiv_iff
  have hQP : Q.under W = P.under W := by
    ext a
    obtain ⟨a', ha'⟩ := hφW a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, ← ha', hQ]
    have := hφ a'
    exact ⟨fun h => by simpa using P.add_mem this h, fun h => by simpa using P.sub_mem h this⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := W) (G := G) Q P hQP
  let ψ : B ≃+* B := φ.trans (MulSemiringAction.toRingEquiv G B g)
  have hψ : P = P.map (ψ : B →+* B) := by
    ext b
    obtain ⟨b, rfl⟩ := ψ.surjective b
    rw [Ideal.map_coe, Ideal.apply_mem_of_equiv_iff, ← hQ b]
    conv_lhs => rw [hg]
    exact Ideal.smul_mem_pointwise_smul_iff
  let e : (B ⧸ P) ≃ₐ[W ⧸ P.under W] (B ⧸ P) :=
    { Ideal.quotientEquiv P P ψ hψ with
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk P (g • φ (algebraMap W B a)) = Ideal.Quotient.mk P (algebraMap W B a)
        rw [Ideal.Quotient.eq]
        obtain ⟨a', ha'⟩ : ∃ a' : W, φ (algebraMap W B a) = algebraMap W B a' :=
          ⟨⟨t a, (ht _).2 a.2⟩, Subtype.ext (hst a)⟩
        have := hφ a
        rw [ha'] at this ⊢
        rwa [smul_algebraMap] }
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (P.under W) P e
  refine ⟨(k : G)⁻¹ * g, fun b hb => ?_⟩
  have h1 : (k : G) • (⟨b, hb⟩ : B) - ψ ⟨b, hb⟩ ∈ P := by
    rw [← Ideal.Quotient.eq]
    exact DFunLike.congr_fun hk (Ideal.Quotient.mk P ⟨b, hb⟩)
  have h2 : (k : G)⁻¹ • ((k : G) • (⟨b, hb⟩ : B) - ψ ⟨b, hb⟩) ∈ P := by
    have h3 : (k : G)⁻¹ • P = P := (k⁻¹).2
    exact h3.le (Ideal.smul_mem_pointwise_smul_iff.2 h1)
  rw [smul_sub, inv_smul_smul, mem_centre] at h2
  rw [← Valuation.map_sub_swap]
  exact h2
end GlobalTheory.IntegralFractionLift
