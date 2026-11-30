-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.exists_siegPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:17.67987+00:00
-- url     : https://prove2.me/submissions/ff38c961-71fa-4f5b-8035-ab83510c80b2

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_e3.hex_c3.Thm_GlobalTheory_SiegelOfTheta_form_coord
import Theorems.hex_98.hex_06.Thm_GlobalTheory_SiegelOfTheta_pull_one
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_SiegelOfTheta_cls_lam
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_SiegelOfTheta_pull_lam
import Theorems.hex_e5.hex_de.Thm_GlobalTheory_SiegelOfTheta_weilIs_of_pow
import Theorems.hex_e1.hex_86.Thm_GlobalTheory_SiegelOfTheta_cls_diag
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_SiegelOfTheta_relAmple_of_pow
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_SiegelOfTheta_eq_one_of_lam
import Theorems.hex_0f.hex_15.Thm_GlobalTheory_SiegelOfTheta_comb_geom
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (g k : ℕ) (J La : Type) [AddCommGroup La] (EF : La → La → ℤ) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] La) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La), (∀ x x' y, EF (x + x') y = EF x y + EF x' y) → (∀ x y y', EF x (y + y') = EF x y + EF x y') → (∀ i j, EF (bas (Pi.single i 1)) (bas (Pi.single j 1)) = Out.stdSymp g i j) → (∀ x y, EF (bas' x) (bas' y) = omegaStd x y) → ∀ (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (ζ : B) (S : Scheme.{0}) (s : S ⟶ Sp o) (s' : S ⟶ Sp B) (t : TObj g k J b s), 1 ≤ k → (∀ (K : Type) [Field K] (x : Sp K ⟶ S) (β : o →+* K) (β' : B →+* K), x ≫ s = spMap β → x ≫ s' = spMap β' → β (b.ζ : o) = β' ζ) → ∃ c : SiegPre g k ζ s', c.Principal ∧ TSieg bas bas' t c := by
  intro hL _ hc g k J La _ EF bas bas' hl hr hb hb' o B _ _ b ζ S s s' t hk hζ
  have hG := hL.globalFns
  haveI := t.ab.comm
  have hΛ : (abelian₂ t.A t.L).IsLB := isLB_lam t.isLB
  have diag : cls _ (pull_isLB hΛ (lift (𝟙 t.A) (𝟙 t.A)).left) = 2 • cls t.L t.isLB :=
    @cls_diag _ hG hc t.pol ‹_›
  let e : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (Fin (2 * g) → ℤ) := bas'.trans bas.symm
  let p : Fin (2 * g) → (𝟙_ (Over S) ⟶ t.A) := t.pt
  have tor : ∀ i, p i ^ k = 1 := t.torsion
  have form : ∀ u v, ∑ i, ∑ j, e u i * e v j * Out.stdSymp g i j = omegaStd u v := fun u v => by
    rw [← hb', ← bas.apply_symm_apply (bas' u), ← bas.apply_symm_apply (bas' v), form_coord EF bas hl hr]
    simp only [hb]
    rfl
  refine ⟨{
    A := t.A
    ab := t.ab
    P := abelian₂ t.A t.L
    isLB := hΛ
    rig₁ := ?_
    rig₂ := ?_
    symm := ?_
    lev := fun a => ∏ i, p i ^ e a i
    lev_add := fun a a' => by simp only [map_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    lev_tors := fun a => ?_
    geom := fun K _ _ x β' z hx hz => ?_ }, ⟨?_, ?_⟩, Iso.refl _, (inferInstance : IsMonHom (𝟙 t.A)), ?_, fun i => ?_⟩
  · rw [← cls_eq_zero_iff (pull_isLB hΛ _), cls_pull hΛ, pull_lam t.isLB t.rigid, pull_one t.isLB t.rigid,
      _root_.one_mul, sub_zero, sub_self]
  · rw [← cls_eq_zero_iff (pull_isLB hΛ _), cls_pull hΛ, pull_lam t.isLB t.rigid, pull_one t.isLB t.rigid,
      _root_.mul_one, sub_zero, sub_self]
  · rw [← cls_eq_iff hΛ (pull_isLB hΛ _), cls_pull hΛ, pull_lam t.isLB t.rigid, cls_lam t.isLB,
      pull_one t.isLB t.rigid, add_zero, mul_comm (snd t.A t.A), sub_right_comm]
  · rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, tor, one_zpow]
  · obtain ⟨β, hβ⟩ : ∃ β : o →+* K, x ≫ s = spMap β := ⟨(Spec.preimage (x ≫ s)).hom, (Spec.map_preimage _).symm⟩
    have hz' : Units.map β.toMonoidHom b.ζ = z := Units.ext ((hζ K x β β' hβ hx).trans hz.symm)
    have cmp : ∀ a : Fin (2 * g) → ℤ, toUnit (Over.mk x) ≫ ∏ i, p i ^ a i = ∏ i, (toUnit (Over.mk x) ≫ p i) ^ a i :=
      fun a => by
        let F : (𝟙_ (Over S) ⟶ t.A) →* (Over.mk x ⟶ t.A) :=
          MonoidHom.mk' (fun y => toUnit (Over.mk x) ≫ y) (MonObj.comp_mul _)
        exact (map_prod F _ _).trans (Finset.prod_congr rfl fun i _ => map_zpow F _ _)
    obtain ⟨h₁, h₂, h₃⟩ := comb_geom hG t hk x β hβ (fun i => toUnit (Over.mk x) ≫ p i)
      (fun i => congrArg (· ≫ p i) (toUnit_unique _ _))
    simp only [cmp]
    refine ⟨fun a => (h₁ _).trans ⟨fun ⟨c, hc⟩ => ⟨e.symm c, ?_⟩, fun ⟨c, hc⟩ => ⟨e c, ?_⟩⟩, fun y hy => ?_,
      fun a a' => ?_⟩
    · rw [← map_nsmul, ← hc, e.symm_apply_apply]
    · rw [hc, map_nsmul]
    · obtain ⟨a, ha⟩ := h₂ y hy
      exact ⟨e.symm a, by rwa [e.apply_symm_apply]⟩
    · have H := weilIs_of_pow hG t.ab t.isLB (pull_isLB hΛ _) 2 diag (h₃ (e a) (e a'))
      rw [form, hz'] at H
      have e' : unitOn (z ^ (2 * omegaStd a a')) = (unitOn z ^ omegaStd a a') ^ 2 := by
        unfold unitOn
        rw [map_zpow, mul_comm, zpow_mul, zpow_ofNat]
      rw [e']
      exact H
  · exact relAmple_of_pow t.ab t.isLB (pull_isLB hΛ _) one_le_two diag t.ample
  · exact @eq_one_of_lam _ t.pol ‹_›
  · refine (cls_eq_iff hΛ (pull_isLB hΛ _)).1 ?_
    rw [cls_pull hΛ]
    simp [pull_id]
  · have : e (bas'.symm (bas (Pi.single i 1))) = Pi.single i 1 := by simp [e]
    show ((∏ j, p j ^ e (bas'.symm (bas (Pi.single i 1))) j) ≫ 𝟙 t.A).left = (p i).left
    rw [this, Category.comp_id, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end GlobalTheory.SiegelOfTheta
