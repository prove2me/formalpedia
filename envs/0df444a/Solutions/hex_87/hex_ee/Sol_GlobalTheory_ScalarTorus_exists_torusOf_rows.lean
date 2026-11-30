-- Prove2me | solution 1 for GlobalTheory.ScalarTorus.exists_torusOf_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:01:05.854242+00:00
-- url     : https://prove2.me/submissions/15b2eecd-d75b-4be6-b4c8-0164a2609bae

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_PeriodTorus_exists_torusOf
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ScalarTorus
open GlobalTheory.PeriodTorus
private theorem mem_lat_basis_map_iff {J K : Type} [Fintype J] (b : Module.Basis K ℝ (EuclideanSpace ℂ J))
    (f : EuclideanSpace ℂ J ≃ₗ[ℝ] EuclideanSpace ℂ J) (x : EuclideanSpace ℂ J) :
    x ∈ I2.lat (b.map f) ↔ f.symm x ∈ I2.lat b := by
  let fz : EuclideanSpace ℂ J ≃ₗ[ℤ] EuclideanSpace ℂ J := f.toAddEquiv.toIntLinearEquiv
  have hr : Set.range (b.map f) = fz '' Set.range b := by
    rw [Module.Basis.coe_map, Set.range_comp]
    congr 1
  show x ∈ Submodule.span ℤ (Set.range (b.map f)) ↔ f.symm x ∈ Submodule.span ℤ (Set.range b)
  rw [hr, ← LinearEquiv.coe_coe, Submodule.span_image, Submodule.mem_map_equiv]
  rfl
end GlobalTheory.ScalarTorus
end

set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ScalarTorus
open GlobalTheory.PeriodTorus
open TorusAtAssembly
namespace GlobalTheory.ScalarTorus
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pm : D.La →+ (Fin g → ℂ)) (t : ℝ) (row : Fin g → ℕ), 0 < t → IsTypeFn H D.p D.q ty → IsPeriod D ty Pm → (∀ a b, (hermForm (Matrix.diagonal fun _ => (t : ℂ)) (Pm a) (Pm b)).im = D.EF a b) → (∀ j, row j < D.mult (ty j)) → (∀ j j', ty j = ty j' → row j = row j' → j = j') → ∃ (T : I2.PT E) (ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T.dim), IsTorusOf D ty Pm (Matrix.diagonal fun _ => (t : ℂ)) T ψ ∧ ∀ j, ∃ h : row j < T.dim (ty j), ψ (Pi.single j 1) = open Classical in (Real.sqrt t : ℂ) • EuclideanSpace.single (⟨ty j, ⟨row j, h⟩⟩ : I2.Idx T.dim) (1 : ℂ) := by
  classical
  intro E _ _ _ H D g ty Pm t row ht hty hP hE hrow hinj
  have hform : ∀ z w : Fin g → ℂ, hermForm (Matrix.diagonal fun _ => (t : ℂ)) z w =
      ∑ j, z j * ((t : ℂ) * (starRingEnd ℂ) (w j)) := by
    intro z w
    simp only [hermForm, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
  have hH : (Matrix.diagonal fun _ : Fin g => (t : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      show star _ = _
      funext i
      simp)
  have hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm (Matrix.diagonal fun _ : Fin g => (t : ℂ)) z z).re := by
    intro z hz
    rw [hform]
    have hterm : ∀ j, z j * ((t : ℂ) * (starRingEnd ℂ) (z j)) = ((t * Complex.normSq (z j) : ℝ) : ℂ) := by
      intro j
      rw [Complex.ofReal_mul, ← Complex.mul_conj]
      ring
    simp only [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    exact Finset.sum_pos' (fun i _ => mul_nonneg ht.le (Complex.normSq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos ht (Complex.normSq_pos.2 hj)⟩
  obtain ⟨T₀, ψ₀, hr, hdim, hHf, hL, hact, heps⟩ := exists_torusOf E H D g ty Pm _ hty hP hH hpos hE
  have hrow' : ∀ j, row j < T₀.dim (ty j) := by
    intro j
    rw [hdim]
    exact hrow j
  let f : Fin g → I2.Idx T₀.dim := fun j => ⟨ty j, ⟨row j, hrow' j⟩⟩
  have hfinj : Function.Injective f := by
    have hc : Function.Injective ((fun i : I2.Idx T₀.dim => (i.1, (i.2 : ℕ))) ∘ f) := by
      intro j j' h
      simp only [Function.comp, f, Prod.mk.injEq] at h
      exact hinj j j' h.1 h.2
    exact Function.Injective.of_comp hc
  have hcard : Fintype.card (Fin g) = Fintype.card (I2.Idx T₀.dim) := by
    have h1 : Fintype.card (Fin g) = ∑ τ, Fintype.card {i // ty i = τ} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv ty).symm
    rw [h1, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.card_fin, hdim τ, ← Nat.card_eq_fintype_card, ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult]
    split_ifs with h
    · exact (hty τ).1 h
    · exact (hty τ).2 h
  let e : Fin g ≃ I2.Idx T₀.dim :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard⟩)
  have he_ty : ∀ i, ty (e.symm i) = i.1 := by
    intro i
    exact congrArg Sigma.fst (e.apply_symm_apply i)
  have hs2 : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  let ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T₀.dim :=
    { toFun := fun z => WithLp.toLp 2 (fun i => (Real.sqrt t : ℂ) * z (e.symm i))
      invFun := fun v j => v (e j) / (Real.sqrt t : ℂ)
      map_add' := by
        intro z w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c z
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
        ring
      left_inv := by
        intro z
        funext j
        simp only [Equiv.symm_apply_apply]
        field_simp
      right_inv := by
        intro v
        ext i
        simp only [Equiv.apply_symm_apply]
        field_simp }
  have hψ : ∀ z i, ψ z i = (Real.sqrt t : ℂ) * z (e.symm i) := fun z i => rfl
  have hψHf : ∀ z w, I2.Hf (ψ z) (ψ w) = hermForm (Matrix.diagonal fun _ => (t : ℂ)) z w := by
    intro z w
    rw [hform]
    unfold I2.Hf
    simp only [hψ]
    refine (e.symm.sum_comp (fun j => (Real.sqrt t : ℂ) * z j * (starRingEnd ℂ) ((Real.sqrt t : ℂ) * w j))).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, Complex.conj_ofReal]
    linear_combination (z j * (starRingEnd ℂ) (w j)) * hs2
  have hψact : ∀ (α : 𝓞 E) z, ψ (fun k => ty k (α : E) * z k) = I2.act α (ψ z) := by
    intro α z
    ext i
    simp only [hψ, I2.act, PiLp.toLp_apply]
    rw [he_ty]
    ring
  let U : I2.Vsp T₀.dim ≃ₗ[ℂ] I2.Vsp T₀.dim := ψ₀.symm.trans ψ
  have hUHf : ∀ x y, I2.Hf (U x) (U y) = I2.Hf x y := by
    intro x y
    have h1 := hHf (ψ₀.symm x) (ψ₀.symm y)
    simp only [LinearEquiv.apply_symm_apply] at h1
    rw [h1, ← hψHf]
    rfl
  have hUact : ∀ (α : 𝓞 E) x, U (I2.act α x) = I2.act α (U x) := by
    intro α x
    obtain ⟨z, rfl⟩ := ψ₀.surjective x
    rw [← hact α z]
    simp only [U, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact hψact α z
  have hUsymm_act : ∀ (α : 𝓞 E) x, U.symm (I2.act α x) = I2.act α (U.symm x) := by
    intro α x
    apply U.injective
    rw [hUact, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hUsymmHf : ∀ x y, I2.Hf (U.symm x) (U.symm y) = I2.Hf x y := by
    intro x y
    rw [← hUHf, U.apply_symm_apply, U.apply_symm_apply]
  have hmem : ∀ x, x ∈ I2.lat (T₀.b.map (U.restrictScalars ℝ)) ↔ U.symm x ∈ I2.lat T₀.b :=
    fun x => mem_lat_basis_map_iff _ _ x
  let T' : I2.PT E :=
    { dim := T₀.dim
      r := T₀.r
      dim_conj := T₀.dim_conj
      b := T₀.b.map (U.restrictScalars ℝ)
      stable := by
        intro α x hx
        rw [hmem] at hx ⊢
        rw [hUsymm_act]
        exact T₀.stable α _ hx
      integral := by
        intro x y hx hy
        rw [hmem] at hx hy
        rw [← hUsymmHf]
        exact T₀.integral _ _ hx hy
      perfect := by
        intro φ
        let m : I2.lat T₀.b →+ I2.lat (T₀.b.map (U.restrictScalars ℝ)) :=
          AddMonoidHom.mk' (fun y => ⟨U y, (hmem _).2 (by rw [U.symm_apply_apply]; exact y.2)⟩)
            (by
              intro a b
              apply Subtype.ext
              simp)
        obtain ⟨x₀, hx₀, hφ⟩ := T₀.perfect (φ.comp m)
        refine ⟨U x₀, (hmem _).2 (by rw [U.symm_apply_apply]; exact hx₀), fun y => ?_⟩
        have hy : U.symm (y : I2.Vsp T₀.dim) ∈ I2.lat T₀.b := (hmem _).1 y.2
        have h1 := hφ ⟨_, hy⟩
        have h2 : m ⟨_, hy⟩ = y := Subtype.ext (U.apply_symm_apply _)
        rw [AddMonoidHom.comp_apply, h2] at h1
        rw [h1, ← hUHf, U.apply_symm_apply]
      eps := fun v => T₀.eps (U.symm v)
      eps_pm := by
        intro x hx
        rw [hmem] at hx
        exact T₀.eps_pm _ hx
      eps_add := by
        intro x hx y hy
        rw [hmem] at hx hy
        rw [map_add, T₀.eps_add _ hx _ hy, hUsymmHf]
      eps_iso := by
        intro x hx h
        rw [hmem] at hx
        exact T₀.eps_iso _ hx fun α => by rw [← hUsymm_act, hUsymmHf]; exact h α }
  have hTL : ∀ v, v ∈ T'.L ↔ U.symm v ∈ I2.lat T₀.b := hmem
  have hTeps : ∀ v, T'.eps v = T₀.eps (U.symm v) := fun v => rfl
  refine ⟨T', ψ, ⟨hr, hdim, hψHf, ?_, hψact, ?_⟩, ?_⟩
  · intro v
    rw [hTL, hL]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← U.apply_symm_apply v, ← ha]
      simp [U]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha]
      simp [U]
  · intro a
    rw [hTeps, ← heps a]
    congr 1
    simp [U]
  · intro j
    refine ⟨hrow' j, ?_⟩
    ext i
    rw [hψ]
    simp only [PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, Pi.single_apply]
    have hiff : e.symm i = j ↔ i = ⟨ty j, ⟨row j, hrow' j⟩⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    rcases em (i = ⟨ty j, ⟨row j, hrow' j⟩⟩) with h | h
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (mt hiff.1 h), if_neg h]
end GlobalTheory.ScalarTorus
