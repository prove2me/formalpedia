-- Prove2me | solution 1 for GlobalTheory.LetterBasis.arcLieBasis_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:00.454165+00:00
-- url     : https://prove2.me/submissions/cd7eecf1-f80f-4314-b473-fc09835d5300

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArc
import Theorems.hex_24.hex_04.Thm_GlobalTheory_LetterBasis_b_of_gtComb
import Theorems.hex_d5.hex_dd.Thm_GlobalTheory_LetterBasis_existsUnique_comb
import Theorems.hex_c7.hex_aa.Thm_GlobalTheory_LetterBasis_isZero_of_lieImg
import Theorems.hex_91.hex_fa.Thm_GlobalTheory_LetterBasis_lieMult_arc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4e.hex_0e.Thm_GlobalTheory_ConstBasis_card_eq_of_lieMult
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ConstBasis_eig_iff
import Theorems.hex_0e.hex_06.Thm_GlobalTheory_ConstBasis_flat_of_injective
import Theorems.hex_0e.hex_b3.Thm_GlobalTheory_ConstBasis_lieMult_arc
import Theorems.hex_c2.hex_cb.Thm_GlobalTheory_ConstBasis_vecMul_map
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_ConstLie_exists_const_basis
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_ConstLin_lieImg_iff_isLieComb
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_EigFlat_eig_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ea.hex_a9.Thm_GlobalTheory_LieEigen_exists_prodPts
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LieEigen_prodPts_prodPts
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_2f.hex_b7.Thm_GlobalTheory_commonEigenvectors_flat_baseChange
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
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
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open Matrix GlobalTheory.LieEigen GlobalTheory.ConstBasis GlobalTheory.Serre
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {K : Type} [Field K] [Algebra c.F K] {a : ArcIn Dw l (RingHom.id c.F) K (algebraMap c.F K)}
  {χ : Sp (PowerSeries K) ⟶ Y.X} (W : Wit Y (a.restrict β) χ)
namespace GlobalTheory.LetterBasis
theorem _root_.solution (hG : Out.GlobalFnsSt) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K))
    (ht : ∀ τ k, GtTanR (e τ k))
    (he : ∀ τ k v, LieImg W (e τ k) v → ∀ x : 𝓞 E, (v ≫ W.t.act.act x).left =
      spMap (epsScaleR (PowerSeries.C (R := K) (algebraMap c.F K (embK c τ x)))) ≫ v.left)
    (hi : ∀ τ, ∃ k₀, ¬ (e τ k₀).IsZero ∧ ∀ cf, prodPts cf (fun k => (e τ k).b) = 1 → ∀ k, k ≠ k₀ → cf k = 0) :
    ArcLieBasis W e := by
  obtain ⟨g, e₀, v, M, hev, hv, hu, hM⟩ := ConstLie.exists_const_basis hG E H Dw l Xo c O β Y K _ _ χ W
  have lin := ConstLin.lieImg_iff_isLieComb hG E H Dw l Xo c O β Y K _ _ χ W
  have := W.t.semi.smooth
  let F := AlgebraicClosure (FractionRing K)
  have := flat_of_injective K (PowerSeries K) PowerSeries.C_injective
  let ρ : (E →+* ℂ) → 𝓞 E → K := fun τ x => algebraMap c.F K (embK c τ x)
  let M' : 𝓞 E → Matrix (Fin g) (Fin g) (PowerSeries K) := fun x => (M x).map (PowerSeries.C (R := K))
  have hM' : ∀ x i, IsLieComb (M' x i) v (v i ≫ W.t.act.act x) := hM
  choose u hu using fun τ k => (hu _ (ht τ k)).exists
  have img : ∀ τ k, LieImg W (e τ k) (prodPts (fun j => PowerSeries.C (R := K) (u τ k j)) v) := fun τ k =>
    (lin g _ e₀ _ v _ (fun i => (hev i).2) (hu τ k)).2 ((Chart.isLieComb_iff _ _ _).2 rfl)
  have p0 : prodPts 0 v = 1 := by
    simpa [prodPts] using (prodPts_prodPts hv.1 (m := 0) Fin.elim0 Fin.elim0).symm
  have eig : ∀ τ k x, u τ k ᵥ* M x = ρ τ x • u τ k := fun τ k x => funext fun i => PowerSeries.C_injective (R := K)
    (((PowerSeries.C (R := K)).map_vecMul (M x) (u τ k) i).trans
      ((congrFun ((eig_iff hv hM' _ _ _).1 (he τ k _ (img τ k) x)) i).trans (map_mul _ _ _).symm))
  have ind : ∀ τ, LinearIndependent K (u τ) := fun τ => Fintype.linearIndependent_iff.2 fun cf h => by
    obtain ⟨k₀, h₀, hk⟩ := hi τ
    obtain ⟨ν, hν⟩ := ConstLie.exists_gtComb cf (e τ)
    have z : ν.IsZero := isZero_of_lieImg W hG ((lin _ cf (e τ) ν _ 1 (img τ) hν).2 (by
      rw [Chart.isLieComb_iff, prodPts_prodPts hv.1, ← p0]
      refine congrArg (prodPts · v) (funext fun j => ?_)
      have := congrArg (PowerSeries.C (R := K)) (congrFun h j)
      simpa [Finset.sum_apply] using this.symm))
    have hk' := hk cf ((b_of_gtComb hν).symm.trans z.1)
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hk' k hk, zero_smul]) (by simp)] at h
    intro k
    by_cases hkk : k = k₀
    · subst hkk
      refine (smul_eq_zero.1 h).resolve_right fun h₁ => h₀ (isZero_of_lieImg W hG ?_)
      have := img τ k
      rwa [h₁, show (fun j => PowerSeries.C (R := K) ((0 : Fin g → K) j)) = 0 from funext fun _ => map_zero _,
        p0] at this
    · exact hk' k hkk
  have key : ∀ τ (w : Fin g → PowerSeries K), (∀ x, w ᵥ* M' x = PowerSeries.C (R := K) (ρ τ x) • w) →
      ∃! cf : Fin (Dw.mult τ) → PowerSeries K, w = ∑ k, cf k • (fun j => PowerSeries.C (R := K) (u τ k j)) := by
    intro τ
    obtain ⟨n, u', hu₁, hu'⟩ := (commonEigenvectors_flat_baseChange K (𝓞 E) g 0 M (ρ τ)).2
    have flat := (commonEigenvectors_flat_baseChange K (𝓞 E) g n M (ρ τ)).1 K u' hu₁ (by simpa using hu')
    have hm : ∀ x, (M' x).map ((algebraMap K F).comp PowerSeries.constantCoeff) = (M x).map (algebraMap K F) :=
      fun x => by ext i j; simp [M']
    obtain rfl := card_eq_of_lieMult hv hM' _ (lieMult_arc W F τ) (fun k j => algebraMap K F (u' k j))
      (fun k x => by
        rw [hm]
        exact vecMul_map _ (hu₁ k x))
      (fun w hw => flat F w fun i => (congrArg (w ᵥ* ·) (hm i)).symm.trans (hw i))
    exact (commonEigenvectors_flat_baseChange K (𝓞 E) g _ M (ρ τ)).1 K (u τ) (eig τ) (by
      simpa using fun w hw => existsUnique_comb (ind τ) (fun k => (hu' _ (eig τ k)).exists) (hu' w hw).exists)
      (PowerSeries K)
  refine ⟨_, img, fun τ => ⟨fun k => ⟨isTangent_prodPts hv.1 _, he τ k _ (img τ k)⟩, fun w hw he => ?_⟩⟩
  obtain ⟨d, rfl⟩ := exists_prodPts hv hw
  refine (existsUnique_congr fun cf => ?_).1 (key τ d fun x => (eig_iff hv hM' _ _ _).1 (he x))
  rw [Chart.isLieComb_iff, prodPts_prodPts hv.1, (prodPts_injective hv).eq_iff]
end GlobalTheory.LetterBasis
