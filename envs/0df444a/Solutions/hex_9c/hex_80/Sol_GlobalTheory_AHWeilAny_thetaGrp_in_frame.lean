-- Prove2me | solution 1 for GlobalTheory.AHWeilAny.thetaGrp_in_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:33.624887+00:00
-- url     : https://prove2.me/submissions/ce041a28-7c97-4ef1-a5d8-35f982fd39ce

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsConstOfCover
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenThetaAbelianVariety
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_67.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingRiemannForm
import Theorems.hex_ff.hex_bd.Thm_GlobalTheory_AHWeilAny_exists_chart_at
import Theorems.hex_f4.hex_0e.Thm_GlobalTheory_AHWeilAny_im_hermForm_int
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_CommutatorPairing_lift_translPt
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaGroupFrame_exists_const_of_cover
import Theorems.hex_f4.hex_5d.Thm_GlobalTheory_ThetaGroupFrame_exp_herm_eq
import Theorems.hex_20.hex_78.Thm_GlobalTheory_ThetaGroupFrame_lift_translPt
import Theorems.hex_6b.hex_ed.Thm_GlobalTheory_ThetaGroupFrame_top_le_inf
import Theorems.hex_c4.hex_18.Thm_GlobalTheory_ThetaGroupFrame_top_le_wchart_two
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_80.hex_07.Thm_GlobalTheory_WeilExp_lift_translPt
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_2d.hex_81.Thm_GlobalTheory_holFamily_lift
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_fa.hex_a0.Thm_P2M_GlobalTheory_ThetaGroupFrame_valAt__gen_two_a0adc35401ff
import Theorems.hex_eb.hex_ab.Thm_P2M_GlobalTheory_ThetaGroupFrame_valAt__unit_ne_zero_1f417e79e6fc
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology
open scoped BigOperators Real
open GlobalTheory GlobalTheory.AHWeilAny
namespace GlobalTheory.AHWeilAny
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} (hL : L.IsLB) {n : ℕ} (u : HolUnif A L n)
    {Hm : Matrix (Fin n) (Fin n) ℂ} {χ : u.Λ → ℂ} (hAH : u.IsAH Hm χ) (k : ℕ) (a : u.Λ) (hk : 0 < k)
    (T : Over (Sp ℂ)) (p : 𝟙_ (Over (Sp ℂ)) ⟶ T) (θ : Out.ThetaGrp A L k T)
    (hθ : p ≫ θ.pt = u.ex ((k : ℂ)⁻¹ • (a : Fin n → ℂ))) :
    ∃ C : ℂ, ∀ (j : Fin 2 → L.ι) z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U (j 0) →
      ⊤ ≤ (u.ex (z + (k : ℂ)⁻¹ • (a : Fin n → ℂ))).left ⁻¹ᵁ L.U (j 1) →
      valAt' (lift p (u.ex z)).left _ (θ.φ.s j).val * u.fr (j 1) (z + (k : ℂ)⁻¹ • (a : Fin n → ℂ)) ^ k =
        C * cexp (-(Real.pi * (z ⬝ᵥ Hm.mulVec (star (a : Fin n → ℂ))))) * u.fr (j 0) z ^ k := by
  have hv := GlobalTheory.valAt'_rules
  have hp := GlobalTheory.holFamily_lift hv
  have hint := im_hermForm_int hL u hAH
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨hH, -, hχ, hfr⟩ := hAH
  set b : Fin n → ℂ := (k : ℂ)⁻¹ • (a : Fin n → ℂ) with hb
  have h₀ : ∀ z, (lift p (u.ex z)).left ≫ (snd T A).left = (u.ex z).left := fun z => by
    rw [← Over.comp_left, lift_snd]
  have h₁ : ∀ z, (lift p (u.ex z)).left ≫ (Out.translPt A θ.pt).left = (u.ex (z + b)).left :=
    fun z => by rw [← Over.comp_left, ThetaGroupFrame.lift_translPt, hθ, ← u.ex_add, add_comm]
  have hl : ∀ z, ∀ l ∈ u.Λ, u.ex (z + l) = u.ex z := fun z l hl => by
    rw [u.ex_add, (u.ker l).2 hl, _root_.mul_one]
  have hl' : ∀ z, ∀ l ∈ u.Λ, u.ex (z + l + b) = u.ex (z + b) := fun z l h => by
    rw [add_right_comm, hl _ _ h]
  let V : L.ι → Set (Fin n → ℂ) := fun i => {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i}
  have hV : ∀ i, IsOpen (V i) := fun i => (u.hol _ 0).1
  have hVc : ∀ z, ∃ i, z ∈ V i := fun z => exists_chart_at hL (u.ex z)
  let D : (Fin 2 → L.ι) → Set (Fin n → ℂ) := fun j => V (j 0) ∩ (fun z => z + b) ⁻¹' V (j 1)
  let F : (Fin 2 → L.ι) → (Fin n → ℂ) → ℂ := fun j z =>
    valAt' (lift p (u.ex z)).left _ (θ.φ.s j).val
  have hF : ∀ j, DifferentiableOn ℂ (F j) (D j) := fun j => by
    have h := (hp (Fin n → ℂ) Set.univ T A (fun _ => p) u.ex
      (fun U f => ⟨by simpa using isOpen_const, differentiableOn_const _⟩)
      (fun U f => by simpa using u.hol U f) _ (θ.φ.s j).val).2
    refine h.mono fun z hz => ⟨trivial, ?_⟩
    exact (ThetaGroupFrame.top_le_wchart_two L _ _ j _ _ _ (h₀ z) (h₁ z)).2 hz
  let G : (Fin 2 → L.ι) → (Fin n → ℂ) → ℂ := fun j z =>
    F j z * u.fr (j 1) (z + b) ^ k / u.fr (j 0) z ^ k *
      cexp (Real.pi * (z ⬝ᵥ Hm.mulVec (star (a : Fin n → ℂ))))
  obtain ⟨C, hC⟩ := ThetaGroupFrame.exists_const_of_cover D G
    (fun j => (hV _).inter ((hV _).preimage (by fun_prop)))
    (fun z => by
      obtain ⟨i, hi⟩ := hVc z
      obtain ⟨i', hi'⟩ := hVc (z + b)
      exact ⟨![i, i'], hi, hi'⟩)
    (fun j => by
      have d0 : DifferentiableOn ℂ (u.fr (j 0)) (D j) := (u.fr_hol _).mono Set.inter_subset_left
      have d1 : DifferentiableOn ℂ (fun z => u.fr (j 1) (z + b)) (D j) :=
        (u.fr_hol (j 1)).comp (f := fun z => z + b) (by fun_prop) (fun z hz => hz.2)
      have d2 : DifferentiableOn ℂ (fun z => F j z * u.fr (j 1) (z + b) ^ k * (u.fr (j 0) z ^ k)⁻¹)
          (D j) := ((hF j).mul (d1.pow k)).mul
        ((d0.pow k).inv (fun z hz => pow_ne_zero _ (u.fr_ne _ _ hz.1)))
      refine DifferentiableOn.mul d2 ?_
      refine Differentiable.differentiableOn ?_
      unfold dotProduct
      fun_prop)
    (fun j j' z hz hz' => by
      have e := ThetaGroupFrame.valAt'_gen_two hv L _ _ k θ.φ θ.isGen _ _ _ (h₀ z) (h₁ z) j j' hz.1 hz.2
        hz'.1 hz'.2
      have c0 := u.fr_compat _ _ z (ThetaGroupFrame.top_le_inf _ hz.1 hz'.1)
      have c1 := u.fr_compat _ _ (z + b) (ThetaGroupFrame.top_le_inf _ hz.2 hz'.2)
      have n0 := ThetaGroupFrame.valAt'_unit_ne_zero hv _ _ (ThetaGroupFrame.top_le_inf _ hz.1 hz'.1)
        (L.g (j 0) (j' 0))
      have n1 := ThetaGroupFrame.valAt'_unit_ne_zero hv _ _ (ThetaGroupFrame.top_le_inf _ hz.2 hz'.2)
        (L.g (j 1) (j' 1))
      have n2 := u.fr_ne _ _ hz'.1
      have e' : F j z = _ * F j' z := e
      simp only [G]
      rw [e', c0, c1]
      generalize valAt' (u.ex z).left _ (L.g (j 0) (j' 0)).val = g0 at *
      generalize valAt' (u.ex (z + b)).left _ (L.g (j 1) (j' 1)).val = g1 at *
      field_simp
      ring)
    u.full
    (fun j z hz l hlm => by
      have m0 : z + l ∈ V (j 0) := by
        change ⊤ ≤ (u.ex (z + l)).left ⁻¹ᵁ _
        rw [hl z l hlm]; exact hz.1
      have m1 : z + l + b ∈ V (j 1) := by
        change ⊤ ≤ (u.ex (z + l + b)).left ⁻¹ᵁ _
        rw [hl' z l hlm]; exact hz.2
      refine ⟨⟨m0, m1⟩, ?_⟩
      have eF : F j (z + l) = F j z := by simp only [F]; rw [hl z l hlm]
      have f0 := hfr ⟨l, hlm⟩ _ z hz.1
      have f1 := hfr ⟨l, hlm⟩ _ (z + b) hz.2
      have nχ : χ ⟨l, hlm⟩ ≠ 0 := fun h => by simpa [h] using hχ ⟨l, hlm⟩
      have n0 := u.fr_ne _ _ m0
      obtain ⟨N, hN⟩ := hint ⟨l, hlm⟩ a
      have ee := ThetaGroupFrame.exp_herm_eq hH l a N hN
      have eb : cexp (Real.pi * (b ⬝ᵥ Hm.mulVec (star l))) ^ k =
          cexp (Real.pi * ((a : Fin n → ℂ) ⬝ᵥ Hm.mulVec (star l))) := by
        rw [← Complex.exp_nat_mul, hb, smul_dotProduct, smul_eq_mul]
        congr 1
        field_simp
      simp only [G]
      rw [eF, f0, f1, add_right_comm z l b]
      simp only [add_dotProduct, mul_add, Complex.exp_add, mul_pow, ee, eb]
      field_simp)
  refine ⟨C, fun j z hz hz' => ?_⟩
  have h := hC j z ⟨hz, hz'⟩
  have n0 := u.fr_ne _ _ hz
  rw [← h, Complex.exp_neg]
  simp only [G, F]
  field_simp
end GlobalTheory.AHWeilAny
