-- Prove2me | solution 2 for GlobalTheory.ShortBlock.shortValAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:33.413564+00:00
-- url     : https://prove2.me/submissions/92248014-7cd0-44bf-9add-ae16d130b46d

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_ShortBlock_zCard_block
import Theorems.hex_e9.hex_16.Thm_GlobalTheory_ShortBlock_mIdx_block
import Theorems.hex_1d.hex_e7.Thm_GlobalTheory_ShortBlock_inZh_append
import Theorems.hex_13.hex_03.Thm_GlobalTheory_ShortBlock_geoInj_append
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_ShortBlock_sum_blockPoly
import Theorems.hex_59.hex_82.Thm_GlobalTheory_ShortBlock_totalDegree_blockPoly
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_ShortBlock_finsum_block
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_FramedBaseChange_spMap_spMap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_ShortCompare_exists_pull
import Theorems.hex_7b.hex_48.Thm_GlobalTheory_ShortValue_finite_levelQuotient
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
section Poly
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}
end Poly
section Index
variable {E : Type} [Field E] [NumberField E] {n₁ n₂ : ℕ}
end Index
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem dualMap_comp_jet_harmonics {S T U : Type} [CommRing S] [CommRing T] [CommRing U] (φ : S →+* T) (ψ : T →+* U) :
    dualMap (ψ.comp φ) = (dualMap ψ).comp (dualMap φ) := by
  unfold dualMap
  ext x <;> simp
private theorem PPx_le_preimage {S T : Type} [CommRing S] [CommRing T] (x : Sp S ⟶ Xo.X) (x' : Sp T ⟶ Xo.X)
    (pm : (Over.mk x' ⊗ Xo.univ.t.G).left ⟶ (Over.mk x ⊗ Xo.univ.t.G).left)
    (h : pm ≫ Over.Hom.left (snd (Over.mk x) Xo.univ.t.G) = Over.Hom.left (snd (Over.mk x') Xo.univ.t.G))
    (i : Fin 1 → Xo.univ.t.PP.L.ι) : (PPx x').U i ≤ pm ⁻¹ᵁ (PPx x).U i := by
  unfold PPx LPow LB.LinComb
  dsimp only
  unfold LB.wchart
  intro p hp
  rw [← h] at hp
  simp only [Scheme.Hom.comp_base, TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage] at hp
  simpa using hp
private theorem frMap_comp' {S T U : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    [CommRing U] [Algebra c.F U] {φ : S →ₐ[c.F] T} {ψ : T →ₐ[c.F] U} {y : FrPt Xo c S} {y' : FrPt Xo c T}
    {y'' : FrPt Xo c U} (h₁ : FrMap φ y y') (h₂ : FrMap ψ y' y'') : FrMap (ψ.comp φ) y y'' := by
  obtain ⟨hx₁, hu₁, pm₁, hs₁, hf₁, ha₁⟩ := h₁
  obtain ⟨hx₂, hu₂, pm₂, hs₂, hf₂, ha₂⟩ := h₂
  refine ⟨?_, ?_, pm₂ ≫ pm₁, ?_, ?_, ?_⟩
  · rw [hx₂, hx₁, ← Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  · intro τ i
    rw [hu₂, hu₁, ← Category.assoc, FramedBaseChange.spMap_spMap, ← dualMap_comp_jet_harmonics]
    rfl
  · rw [Category.assoc, hs₁, hs₂]
  · rw [Category.assoc, hf₁, ← Category.assoc, hf₂, Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  · intro i h
    have e₁ := PPx_le_preimage y.x y'.x pm₁ hs₁ i
    have e₂ := PPx_le_preimage y'.x y''.x pm₂ hs₂ i
    rw [← Scheme.Hom.appLE_comp_appLE pm₂ pm₁ _ _ _ e₁ e₂, CommRingCat.hom_comp, RingHom.comp_apply,
      ha₁ i e₁, ha₂ i e₂]
private theorem frMap_cancel' {S T U : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    [CommRing U] [Algebra c.F U] {φ : S →ₐ[c.F] T} {ψ : T →ₐ[c.F] U} {y : FrPt Xo c S} {y' : FrPt Xo c T}
    {y'' : FrPt Xo c U} (h₁ : FrMap φ y y') (h₂ : FrMap (ψ.comp φ) y y'') : FrMap ψ y' y'' := by
  obtain ⟨hx₁, hu₁, pm₁, hs₁, hf₁, ha₁⟩ := h₁
  obtain ⟨hx₂, hu₂, pm₂, hs₂, hf₂, ha₂⟩ := h₂
  have hx : y''.x = spMap ψ.toRingHom ≫ y'.x := by
    rw [hx₂, hx₁, ← Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  refine ⟨hx, ?_, ?_⟩
  · intro τ i
    rw [hu₂, hu₁, ← Category.assoc, FramedBaseChange.spMap_spMap, ← dualMap_comp_jet_harmonics]
    rfl
  · have tf : ∀ {R : Type} [CommRing R] (x : Sp R ⟶ Xo.X),
        Over.Hom.left (fst (Over.mk x) Xo.univ.t.G) = Limits.pullback.fst x Xo.univ.t.G.hom := fun _ => rfl
    have ts : ∀ {R : Type} [CommRing R] (x : Sp R ⟶ Xo.X),
        Over.Hom.left (snd (Over.mk x) Xo.univ.t.G) = Limits.pullback.snd x Xo.univ.t.G.hom := fun _ => rfl
    rw [tf, tf] at hf₁ hf₂
    rw [ts, ts] at hs₁ hs₂
    let pm : Gx y''.x ⟶ Gx y'.x := Limits.pullback.lift
      (Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom) (Limits.pullback.snd y''.x Xo.univ.t.G.hom)
      (by
        change (Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom) ≫ y'.x = _
        rw [Category.assoc, ← hx]
        exact Limits.pullback.condition)
    have hsn : pm ≫ Limits.pullback.snd y'.x Xo.univ.t.G.hom = Limits.pullback.snd y''.x Xo.univ.t.G.hom :=
      Limits.pullback.lift_snd _ _ _
    have hfn : pm ≫ Limits.pullback.fst y'.x Xo.univ.t.G.hom =
        Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom :=
      Limits.pullback.lift_fst _ _ _
    have hpm : pm ≫ pm₁ = pm₂ := by
      apply Limits.pullback.hom_ext
      · simp only [Over.mk_hom]
        rw [Category.assoc, hf₁, ← Category.assoc, hfn, Category.assoc, FramedBaseChange.spMap_spMap, hf₂]
        rfl
      · simp only [Over.mk_hom]
        rw [Category.assoc, hs₁, hsn, hs₂]
    refine ⟨pm, ?_, ?_, ?_⟩
    · rw [ts, ts]
      exact hsn
    · rw [tf, tf]
      exact hfn
    · intro i h
      have e₁ := PPx_le_preimage y.x y'.x pm₁ (by rw [ts, ts]; exact hs₁) i
      have e₂ := PPx_le_preimage y.x y''.x pm₂ (by rw [ts, ts]; exact hs₂) i
      rw [← ha₁ i e₁, ← ha₂ i e₂, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
      have key : ∀ (g : Gx y''.x ⟶ Gx y.x) (hg : g = pm₂) (hh : (PPx y''.x).U i ≤ g ⁻¹ᵁ (PPx y.x).U i),
          (Scheme.Hom.appLE g ((PPx y.x).U i) ((PPx y''.x).U i) hh).hom (y.s.f i) =
            (Scheme.Hom.appLE pm₂ ((PPx y.x).U i) ((PPx y''.x).U i) e₂).hom (y.s.f i) := by
        rintro g rfl hh
        rfl
      exact key _ hpm _
private theorem exists_faithfullyFlat_refinement {S S₁ S₂ : Type} [CommRing S] [Algebra c.F S] [CommRing S₁] [Algebra c.F S₁]
    [CommRing S₂] [Algebra c.F S₂] (φ₁ : S →ₐ[c.F] S₁) (φ₂ : S →ₐ[c.F] S₂) (h₁ : φ₁.FaithfullyFlat)
    (h₂ : φ₂.FaithfullyFlat) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.F T) (ψ₁ : S₁ →ₐ[c.F] T) (ψ₂ : S₂ →ₐ[c.F] T),
      ψ₁.comp φ₁ = ψ₂.comp φ₂ ∧ (ψ₁.comp φ₁).FaithfullyFlat := by
  let _ : Algebra S S₁ := φ₁.toRingHom.toAlgebra
  let _ : Algebra S S₂ := φ₂.toRingHom.toAlgebra
  have _ : Module.FaithfullyFlat S S₁ := h₁
  have _ : Module.FaithfullyFlat S S₂ := h₂
  let _ : Algebra c.F (TensorProduct S S₁ S₂) :=
    ((algebraMap S (TensorProduct S S₁ S₂)).comp (algebraMap c.F S)).toAlgebra
  have hl : ∀ s : S, (φ₁ s ⊗ₜ[S] (1 : S₂)) = algebraMap S (TensorProduct S S₁ S₂) s := fun s =>
    (Algebra.TensorProduct.algebraMap_apply s).symm
  have hr : ∀ s : S, ((1 : S₁) ⊗ₜ[S] φ₂ s) = algebraMap S (TensorProduct S S₁ S₂) s := fun s =>
    (Algebra.TensorProduct.algebraMap_apply' s).symm
  let ψ₁ : S₁ →ₐ[c.F] TensorProduct S S₁ S₂ :=
    { Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rw [← φ₁.commutes r, hl]
        rfl }
  let ψ₂ : S₂ →ₐ[c.F] TensorProduct S S₁ S₂ :=
    { (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] TensorProduct S S₁ S₂).toRingHom with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        rw [← φ₂.commutes r, hr]
        rfl }
  have heq : ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
    ext s
    change φ₁ s ⊗ₜ[S] (1 : S₂) = (1 : S₁) ⊗ₜ[S] φ₂ s
    rw [hl, hr]
  refine ⟨TensorProduct S S₁ S₂, inferInstance, inferInstance, ψ₁, ψ₂, heq, ?_⟩
  have hc : (ψ₁.comp φ₁).toRingHom = algebraMap S (TensorProduct S S₁ S₂) := by
    ext s
    exact hl s
  change RingHom.FaithfullyFlat (ψ₁.comp φ₁).toRingHom
  rw [hc, RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.trans S S₁ (TensorProduct S S₁ S₂)
end GlobalTheory.ShortBlock
namespace GlobalTheory
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ShortBlock
theorem _root_.solution (hC : ChartIndepSt2) [StarRing (𝓞 E)] (nab : NabV Xo c) (hn : IsNab Xo c nab)
    {n₁ n₂ : ℕ} {Λ₁ : GenLat E n₁} {Λ₂ : GenLat E n₂} {N : ℕ} {a₁ a₂ : (E →+* ℂ) × ℕ → ℕ}
    {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (p₁ : P₁ ∈ harmL c Λ₁ a₁) (p₂ : P₂ ∈ harmL c Λ₂ a₂)
    (w₁ : (Fin n₁ → LevQ Dw l) → c.F) (w₂ : (Fin n₂ → LevQ Dw l) → c.F)
    {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {v₁ v₂ : S}
    (h₁ : ShortValAt Xo c nab w₁ Λ₁ 1 N P₁ y v₁) (h₂ : ShortValAt Xo c nab w₂ Λ₂ 1 N P₂ y v₂) :
    ShortValAt Xo c nab (BlockLatticeAdmissibility.blockDat w₁ w₂) (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) 1 N (BlockLatticeAdmissibility.blockPoly P₁ P₂) y (v₁ * v₂) := by
  have hH₁ : P₁ ∈ HHa Dw.mult n₁ c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a₁ (τ, i)) := by
    unfold harmL at p₁
    exact p₁.1
  have hH₂ : P₂ ∈ HHa Dw.mult n₂ c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a₂ (τ, i)) := by
    unfold harmL at p₂
    exact p₂.1
  unfold ShortValAt at h₁ h₂
  obtain ⟨S₁, _, _, φ₁, y₁, z₁, tp₁, F₁, hφ₁, hm₁, hz₁, hg₁, ht₁, hF₁, hv₁⟩ := h₁
  obtain ⟨S₂, _, _, φ₂, y₂, z₂, tp₂, F₂, hφ₂, hm₂, hz₂, hg₂, ht₂, hF₂, hv₂⟩ := h₂
  obtain ⟨T, _, _, ψ₁, ψ₂, heq, hff⟩ := exists_faithfullyFlat_refinement φ₁ φ₂ hφ₁ hφ₂
  obtain ⟨yT, hyT⟩ := FramedBaseChange.exists_frMap abelianSchemeLaws_all.1 E H Dw l Xo c S₁ T ψ₁ y₁
  have hmT : FrMap (ψ₁.comp φ₁) y yT := frMap_comp' hm₁ hyT
  have hyT₂ : FrMap ψ₂ y₂ yT := frMap_cancel' hm₂ (heq ▸ hmT)
  obtain ⟨z₁', tp₁', F₁', hz₁', hg₁', ht₁', hF₁', hs₁'⟩ :=
    ShortCompare.exists_pull hC nab hn Λ₁ N a₁ P₁ hH₁ ψ₁ y₁ yT hyT z₁ tp₁ F₁ hz₁ hg₁ ht₁ hF₁
  obtain ⟨z₂', tp₂', F₂', hz₂', hg₂', ht₂', hF₂', hs₂'⟩ :=
    ShortCompare.exists_pull hC nab hn Λ₂ N a₂ P₂ hH₂ ψ₂ y₂ yT hyT₂ z₂ tp₂ F₂ hz₂ hg₂ ht₂ hF₂
  have hzc := zCard_block Λ₁ Λ₂ N (Dw.p + Dw.q)
  let e : Fin ((BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).zCard N (Dw.p + Dw.q)) ≃
      Fin (Λ₁.zCard N (Dw.p + Dw.q)) × Fin (Λ₂.zCard N (Dw.p + Dw.q)) :=
    (finCongr hzc).trans finProdFinEquiv.symm
  unfold ShortValAt
  refine ⟨T, inferInstance, inferInstance, ψ₁.comp φ₁, yT,
    fun i => Fin.append (z₁' (e i).1) (z₂' (e i).2),
    fun q => Fin.append (tp₁' (fun j => q (Fin.castAdd n₂ j))) (tp₂' (fun j => q (Fin.natAdd n₁ j))),
    fun q i => Fin.append (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1) (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2),
    hff, hmT, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact inZh_append (hz₁' _) (hz₂' _)
  · exact geoInj_append e hg₁' hg₂'
  · intro q b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left]
      exact ht₁' _ j
    · simp only [Fin.append_right]
      exact ht₂' _ j
  · intro q i b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left]
      exact hF₁' _ _ j
    · simp only [Fin.append_right]
      exact hF₂' _ _ j
  · have hψφ : ∀ s, (ψ₁.comp φ₁) s = ψ₁ (φ₁ s) := fun s => rfl
    have hψφ₂ : ∀ s, ψ₁ (φ₁ s) = ψ₂ (φ₂ s) := fun s => by rw [← hψφ, heq]; rfl
    rw [map_mul, hψφ, hψφ, hψφ₂ v₂, hv₁, hv₂]
    have fin₁ := GlobalTheory.ShortValue.finite_levelQuotient Dw l
    simp only [map_mul ψ₁, map_mul ψ₂, AlgHom.commutes]
    rw [map_finsum ψ₁ (Set.toFinite _), map_finsum ψ₂ (Set.toFinite _)]
    simp only [map_mul ψ₁, map_mul ψ₂, AlgHom.commutes, hs₁', hs₂']
    have key : ∀ (q : Fin (n₁ + n₂) → LevQ Dw l) (i : Fin ((BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).zCard N (Dw.p + Dw.q))),
        (∑ m ∈ (BlockLatticeAdmissibility.blockPoly P₁ P₂).support, algebraMap c.F T ((BlockLatticeAdmissibility.blockPoly P₁ P₂).coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (Fin.append (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1)
            (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2) b) (colOf m b)) =
        (∑ m ∈ P₁.support, algebraMap c.F T (P₁.coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1 b) (colOf m b)) *
        ∑ m ∈ P₂.support, algebraMap c.F T (P₂.coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2 b) (colOf m b) :=
      fun q i => sum_blockPoly (fun F m => nab yT ((N : ℤ) ^ 2) F m) _ _ P₁ P₂
    simp only [key, BlockLatticeAdmissibility.blockDat]
    have hfb := finsum_block (K := c.F) (S := T) e w₁ w₂
      (fun q j => ∑ m ∈ P₁.support, algebraMap c.F T (P₁.coeff m) * ∏ b, nab yT ((N : ℤ) ^ 2) (F₁' q j b) (colOf m b))
      (fun q j => ∑ m ∈ P₂.support, algebraMap c.F T (P₂.coeff m) * ∏ b, nab yT ((N : ℤ) ^ 2) (F₂' q j b) (colOf m b))
    beta_reduce at hfb
    rw [hfb]
    by_cases h0 : P₁ = 0 ∨ P₂ = 0
    · rcases h0 with h0 | h0 <;> subst h0 <;> simp
    · simp only [not_or] at h0
      have hcard : Nat.card (Fin (n₁ + n₂) → LevQ Dw l) =
          Nat.card (Fin n₁ → LevQ Dw l) * Nat.card (Fin n₂ → LevQ Dw l) := by
        simp [Nat.card_fun, pow_add]
      rw [totalDegree_blockPoly h0.1 h0.2, mIdx_block, hcard]
      simp only [map_mul, Nat.cast_mul, pow_add, mul_inv, inv_one, map_one]
      ring
end GlobalTheory.ShortBlock
