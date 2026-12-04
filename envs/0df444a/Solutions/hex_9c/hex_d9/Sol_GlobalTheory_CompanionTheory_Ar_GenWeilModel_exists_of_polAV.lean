-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GenWeilModel.exists_of_polAV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:08:03.742652+00:00
-- url     : https://prove2.me/submissions/fb452c54-6349-422c-88d9-d78172c05d0c

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_5c.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_WeilIsUniqueOfLocal
import Definitions.hex_1c.hex_4c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsOfPolAV
import Theorems.hex_f8.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_unique
import Theorems.hex_19.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_unitOn_ext
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_unitOn_bij
import Theorems.hex_75.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_unitOn_mul
import Theorems.hex_81.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_unitOn_one
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_95.hex_8a.Thm_GlobalTheory_MulLawTest_mulN
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_PairingLawZeroCounterexample_laws
import Theorems.hex_b5.hex_62.Thm_GlobalTheory_PairingLawZeroCounterexample_lifts
import Theorems.hex_97.hex_9e.Thm_GlobalTheory_PairingLawZeroCounterexample_mul_right
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_PairingLawZeroCounterexample_skew
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_bf.hex_d9.Thm_GlobalTheory_weilIs_alternating_skew_natural
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenWeilModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.GenWeilModel
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (P : PolAV (Spec (CommRingCat.of K)))
    (n : ℕ) (hn : 1 ≤ n) : ∃ e, GenWeil P.A P.L (𝟙 (Spec (CommRingCat.of K))) n e := by
  classical
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  haveI : IsCommMonObj P.A := P.isAb.comm
  obtain ⟨hu, hm, -, -⟩ := GlobalTheory.PairingLawZeroCounterexample.laws.1 _ P n (baseOver _)
  have hex : ∀ x g : baseOver _ ⟶ P.A, ∃ c : Kˣ, x ^ n = 1 → g ^ n = 1 → WeilIs P.A P.L n x g (unitOn c) := by
    intro x g
    by_cases h : x ^ n = 1 ∧ g ^ n = 1
    · obtain ⟨c, hc, -⟩ := hu x g h.1 h.2
      obtain ⟨d, rfl⟩ := (unitOn_bij (R := K)).2 c
      exact ⟨d, fun _ _ => hc⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose e he using hex
  have huq : ∀ (x g : baseOver _ ⟶ P.A) (c : Kˣ), x ^ n = 1 → g ^ n = 1 → WeilIs P.A P.L n x g (unitOn c) →
      c = e x g := fun x g c hx hg h =>
    (unitOn_bij (R := K)).1 ((hu x g hx hg).unique h (he x g hx hg))
  have hmulT : ∀ x y : baseOver _ ⟶ P.A, x ^ n = 1 → y ^ n = 1 → (x * y) ^ n = 1 := fun x y hx hy => by
    rw [mul_pow, hx, hy, _root_.mul_one]
  have hl : ∀ x x' g, x ^ n = 1 → x' ^ n = 1 → g ^ n = 1 → e (x * x') g = e x g * e x' g := fun x x' g a b c =>
    (huq _ _ _ (hmulT _ _ a b) c (by rw [unitOn_mul]; exact hm _ _ _ _ _ (he x g a c) (he x' g b c))).symm
  have hr : ∀ x g g', x ^ n = 1 → g ^ n = 1 → g' ^ n = 1 → e x (g * g') = e x g * e x g' := fun x g g' a b c =>
    (huq _ _ _ a (hmulT _ _ b c)
      (by rw [unitOn_mul]; exact GlobalTheory.PairingLawZeroCounterexample.mul_right P n (he x g a b) (he x g' a c))).symm
  have hnl : ∀ x, x ^ n = 1 → (∀ g, g ^ n = 1 → e x g = 1) → x = 1 := fun x hx h =>
    GlobalTheory.PairingLawZeroCounterexample.laws.2.1 K P n hnK x hx fun y hy => by
      have := he x y hx hy
      rwa [h y hy, unitOn_one] at this
  have hnr : ∀ g, g ^ n = 1 → (∀ x, x ^ n = 1 → e x g = 1) → g = 1 := fun g hg h =>
    GlobalTheory.PairingLawZeroCounterexample.laws.2.1 K P n hnK g hg fun y hy => by
      have := he y g hy hg
      rw [h y hy, unitOn_one] at this
      simpa using GlobalTheory.PairingLawZeroCounterexample.skew P n this
  have hfin : Finite {x : baseOver _ ⟶ P.A // x ^ n = 1} := by
    apply Nat.finite_of_card_ne_zero
    rw [show Nat.card {x : baseOver _ ⟶ P.A // x ^ n = 1} = _ from
      (GlobalTheory.MulLawTest.mulN _ P n hn).2.2.2.2 K (𝟙 _) hnK]
    positivity
  refine ⟨e, hfin, hl, hr, ?_, hnr, ?_⟩
  · intro χ hχ
    let T : Subgroup (baseOver (Spec (CommRingCat.of K)) ⟶ P.A) := (powMonoidHom n).ker
    haveI : Finite T := hfin
    let ch : T → (T →* Kˣ) := fun x => MonoidHom.mk' (fun g => e x g) fun g g' => hr _ _ _ x.2 g.2 g'.2
    let Φ : T →* (T →* Kˣ) := MonoidHom.mk' ch fun x x' => by
      ext g : 1
      exact hl _ _ _ x.2 x'.2 g.2
    have hinj : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun x hx =>
      Subtype.ext (hnl x x.2 fun g hg => DFunLike.congr_fun hx ⟨g, hg⟩)
    haveI : NeZero ((Monoid.exponent T : ℕ) : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity T K
    haveI : Finite (T →* Kˣ) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
    have hbij := hinj.bijective_of_nat_card_le hcard.le
    obtain ⟨x, hx⟩ := hbij.2 (MonoidHom.mk' (fun g : T => χ g) fun g g' => hχ _ _ g.2 g'.2)
    exact ⟨x, x.2, fun g hg => (DFunLike.congr_fun hx ⟨g, hg⟩).symm⟩
  · intro x g hx hg k _ _ i xk gk c hxk hgk
    obtain rfl : xk = ext i ≫ x := Over.OverMorphism.ext hxk
    obtain rfl : gk = ext i ≫ g := Over.OverMorphism.ext hgk
    have hp := (GlobalTheory.weilIs_alternating_skew_natural GlobalTheory.laws_without_cohomology.1 GlobalTheory.PairingLawZeroCounterexample.lifts
      _ P n _).2.2 _ (ext i) x g _ (he x g hx hg)
    have hp' : WeilIs P.A P.L n (ext i ≫ x) (ext i ≫ g) (unitOn (Units.map i.toMonoidHom (e x g))) :=
      unitOn_ext i (e x g) ▸ hp
    have hx' : (ext i ≫ x) ^ n = 1 := by rw [← MonObj.comp_pow, hx, MonObj.comp_one]
    have hg' : (ext i ≫ g) ^ n = 1 := by rw [← MonObj.comp_pow, hg, MonObj.comp_one]
    constructor
    · intro h
      have := (unitOn_bij (R := k)).1
        (((GlobalTheory.PairingLawZeroCounterexample.laws.1 _ P n _).1 _ _ hx' hg').unique h hp')
      rw [this]; rfl
    · intro h
      obtain rfl : c = Units.map i.toMonoidHom (e x g) := Units.ext h
      exact hp'
end GlobalTheory.CompanionTheory.Ar.GenWeilModel
