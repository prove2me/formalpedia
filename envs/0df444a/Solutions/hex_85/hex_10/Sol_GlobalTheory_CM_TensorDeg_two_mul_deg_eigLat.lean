-- Prove2me | solution 1 for GlobalTheory.CM.TensorDeg.two_mul_deg_eigLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:56.027621+00:00
-- url     : https://prove2.me/submissions/0f1e1b03-b872-429e-be0b-b5996f1e4782

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_1a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SingleMemSpanIffOfSelfDual
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_a8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormSumSum
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieTensorLine
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdealStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHomStatement
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOneStatement
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegreeEigenLatticeTensorRankOne
import Theorems.hex_c6.hex_3a.Thm_GlobalTheory_CM_TensorDeg_exists_eigenline
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_79.hex_00.Thm_GlobalTheory_CM_HermNorm_isLieNormSq_form
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CM_LieChar_ell_char
import Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CM_OK_isDedekindDomain_and_projective
import Theorems.hex_31.hex_4d.Thm_GlobalTheory_CM_existsUnique_coord
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_CM_existsUnique_extend_ringOfIntegers_hom
import Theorems.hex_ab.hex_6e.Thm_GlobalTheory_CM_integral_tangent_coordinates
import Theorems.hex_9a.hex_97.Thm_GlobalTheory_CM_lie_tensor_line
import Theorems.hex_e5.hex_8b.Thm_GlobalTheory_CM_splits_iff_card
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0e.hex_59.Thm_GlobalTheory_T_exists_fractionalIdeal_traceForm_rank_one
import Theorems.hex_af.hex_e6.Thm_GlobalTheory_T_exists_lieRepresentation_eigenLattices
import Theorems.hex_ff.hex_40.Thm_GlobalTheory_T_exists_unique_cmHermitianLatticeForm
import Theorems.hex_9d.hex_af.Thm_GlobalTheory_T_lieAlgebraSquaredLength_comp_pairing_hom
import Theorems.hex_58.hex_92.Thm_GlobalTheory_T_two_mul_deg_dual_line_cmIdeal
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TensorDeg
namespace GlobalTheory.CM.TensorDeg
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] [NumberField K] (ω : 𝓞 K) (C : Ell H (𝓞 K) ω) (D : Datum H) (ε : ℤˣ) (hK : D.La → D.La → OK H) (T : PAT H (Sp (𝓞 K))) (x : ℝ), Splits E K → D.p + D.q = 1 → IsKForm D ε hK → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → Nonempty (IsTen C D hK T) → C.HasPeriod x → ∀ (F : GenFib T.pol) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h → ∀ τ : 𝓞 E →+* 𝓞 K, τ H.w0 = ω → 2 * deg h (F.eigLat T.t.act τ) = x + Real.log H.d / 2 - Real.log (NumberField.rootDiscr E) := by
  intro hU hL E _ _ _ H K _ _ ω C D ε hK T x hsp hrk hKF hpos ⟨t⟩ ⟨n, hn, hx⟩ F h hh τ hτ
  classical
  obtain ⟨τ₀, hτ₀w, hτ₀⟩ := LieChar.ell_char E H (𝓞 K) ω C
  obtain ⟨τ', hτ'⟩ := (existsUnique_extend_ringOfIntegers_hom τ).exists
  have hext : ∀ σ : E →+* K, σ (H.rt : E) = τ' (H.rt : E) → ∀ k : OK H, σ ((k : 𝓞 E) : E) = τ₀ k := fun σ hσ k => by
    have h2 : (2 : E) * (H.w0 : E) = 1 + (H.rt : E) := by
      simpa [map_ofNat] using congrArg (algebraMap (𝓞 E) E) H.two_weight_eq_one_add_root
    have hw : σ (H.w0 : E) = τ₀ (wK H) := by
      rw [hτ₀w, ← hτ, ← hτ']
      have h3 := congrArg σ h2
      have h4 := congrArg τ' h2
      simp only [map_mul, map_add, map_one, map_ofNat] at h3 h4
      linear_combination (h3 - h4 + hσ) / 2
    obtain ⟨m, rfl, -⟩ := existsUnique_coord H k
    simp only [map_add, map_mul, map_intCast, ← hw]
    simp [wK]
  obtain ⟨𝔞, e, β, h𝔞, he, hrange, hβc, hβ, hform, hnorm⟩ := GlobalTheory.T.exists_fractionalIdeal_traceForm_rank_one E H D ε hK hrk hKF hpos
  obtain ⟨k, hk, hku, -, -, -, -, N, xs, ys, hdual⟩ := GlobalTheory.T.exists_unique_cmHermitianLatticeForm E H D ε
  obtain rfl := hku hK hKF
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := integral_tangent_coordinates K T.pol F
  obtain ⟨r, hr, hr'⟩ := GlobalTheory.T.exists_lieRepresentation_eigenLattices K T.pol F (𝓞 E) T.t.act
  letI : Algebra (OK H) (𝓞 K) := τ₀.toAlgebra
  obtain ⟨hfin, hproj, -⟩ := (OK_isDedekindDomain_and_projective E H).2.2.2.2.2 D.La D.fin D.proj
  obtain ⟨f, -, f2, f3, f4, f5⟩ := lie_tensor_line (𝓞 K) (OK H) C.P.A T.t.G C.act _ D.La t.ten C.v hfin hproj C.basis hτ₀
  choose co hco hcou using fun z => c1 (f z) ((f2 _).2 ⟨z, rfl⟩)
  have coadd : ∀ z z', co (z + z') = co z + co z' := fun z z' =>
    (hcou _ _ (by rw [f3]; exact c3 _ _ _ _ (hco z) (hco z'))).symm
  have cosmul : ∀ (a : 𝓞 K) z, co (a • z) = a • co z := fun a z =>
    (hcou _ _ (c4 _ _ _ _ (hco z) (f4 a z))).symm
  let c : D.La →+ (Fin F.P₀.g → K) := AddMonoidHom.mk' (fun a => co (TensorProduct.tmul (OK H) 1 a)) fun a b => by
    rw [TensorProduct.tmul_add, coadd]
  have hc : ∀ a, F.IsCoord (C.v ≫ t.ten.tmul a) (c a) := fun a => f5 a ▸ hco _
  have hlat : F.lieLat = Submodule.span (𝓞 K) (Set.range c) := by
    refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨u, hu⟩ := (c5 z).1 hz
      obtain ⟨z', rfl⟩ := (f2 u).1 hu.1
      rw [hcou _ _ hu]
      clear hu hz
      induction z' with
      | zero =>
        have := cosmul 0 0
        rw [zero_smul, zero_smul] at this
        rw [this]
        exact zero_mem _
      | tmul a m =>
        rw [show TensorProduct.tmul (OK H) a m = a • TensorProduct.tmul (OK H) 1 m by
          simp [TensorProduct.smul_tmul'], cosmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      | add z z' hz hz' => rw [coadd]; exact add_mem hz hz'
    · rintro _ ⟨a, rfl⟩
      exact (c5 _).2 ⟨_, hc a⟩
  have hβ' : ∀ s : E →+* ℂ, 0 < (s β).re ∧ (s β).im = 0 := fun s => ⟨hβ s, by
    rw [← Complex.conj_eq_iff_im, ← IsCMField.complexEmbedding_complexConj E s, hβc]⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a, e a ≠ 0 := by
    by_contra! h0
    refine h𝔞 (FractionalIdeal.coeToSubmodule_eq_bot.1 ?_)
    rw [← hrange, LinearMap.range_eq_bot]
    exact LinearMap.ext h0
  have : Finite (E →+* K) := Finite.of_equiv _ (RingHom.equivRatAlgHom E K).symm
  have := Fintype.ofFinite {σ : E →+* K // σ (H.rt : E) = τ' (H.rt : E)}
  obtain ⟨v, hv0, hvn, hv⟩ := exists_eigenline (I := {σ : E →+* K // σ (H.rt : E) = τ' (H.rt : E)}) Subtype.val
    Subtype.val_injective ⟨τ', rfl⟩ τ₀ (wK H) (fun s => by
      intro him
      have h2 : (2 : E) * (H.w0 : E) = 1 + (H.rt : E) := by
        simpa [map_ofNat] using congrArg (algebraMap (𝓞 E) E) H.two_weight_eq_one_add_root
      have h3 := congrArg (s.comp τ') h2
      have h4 := congrArg (s.comp τ') (HostModel.coe_sq_eq_neg H.rt_sq)
      have h5 : s (τ' (H.w0 : E)) = s (τ₀ (wK H)) := congrArg s (hext τ' rfl (wK H))
      simp only [map_mul, map_add, map_one, map_ofNat, map_pow, map_neg, map_natCast, RingHom.comp_apply] at h3 h4
      have h6 := congrArg Complex.im h3
      have h7 := congrArg Complex.re h4
      have h8 : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
      rw [h5] at h6
      simp [him] at h6
      simp [sq, ← h6] at h7
      nlinarith [mul_self_nonneg (s (τ' (H.rt : E))).re]) e
    (fun i a b => by
      rw [← hext i.1 i.2, ← map_mul, Subalgebra.smul_def, map_smul]
      rfl) a₀ ha₀ β hβ' (fun x y => k x y)
    (fun a b => by rw [← hext τ' rfl, hform K (splits_iff_card.1 hsp) τ' a b, finsum_eq_sum_of_fintype])
    N xs ys hdual h n (fun s => (hn s).1) c
    (fun a m => by
      change co _ = _ • co _
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (𝓞 K) a, cosmul]
      rfl) (fun a => r a)
    (fun s a => by
      refine (c1 _ (hc _).1).unique (hc _) ?_
      rw [t.lin, ← Category.assoc]
      exact hr s _ _ (hc a))
    (fun s a => GlobalTheory.T.lieAlgebraSquaredLength_comp_pairing_hom hU hL (𝓞 K) C.P T.pol (t.ten.tmul a) (C.act.act (k a a)) C.v (τ₀ (k a a))
      (s.comp (algebraMap (𝓞 K) K)) (n s) _ inferInstance (C.act.hom _) (t.lam a a) (C.basis.1 0) (hτ₀ _)
      (((hn s).2 _).2 rfl) (HermNorm.isLieNormSq_form hU hL K T.pol F h hh s _ _ (hc a)))
  have hE : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [GlobalTheory.T.two_mul_deg_dual_line_cmIdeal E K _ h _ v τ' 𝔞 β n h𝔞 hv0 (fun s => (hn s).1) hβ' hvn fun z => ?_, hnorm, ← hx]
  · field_simp
    ring
  · rw [(hr' τ z).1, hlat]
    refine Iff.trans (and_congr_right fun _ => forall_congr' fun a => by rw [hτ']; rfl) ((hv z).trans ?_)
    refine exists_congr fun s => and_congr_right fun _ => ⟨fun h1 b hb => ?_, fun h1 b => h1 _ ?_⟩
    · obtain ⟨a, rfl⟩ : b ∈ LinearMap.range e := hrange ▸ hb
      exact h1 a
    · exact (hrange.le ⟨b, rfl⟩ : e b ∈ (𝔞 : Submodule (𝓞 E) E))
end GlobalTheory.CM.TensorDeg
