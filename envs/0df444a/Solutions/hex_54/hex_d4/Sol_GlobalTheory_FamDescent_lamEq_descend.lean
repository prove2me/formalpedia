-- Prove2me | solution 1 for GlobalTheory.FamDescent.lamEq_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:21.50255+00:00
-- url     : https://prove2.me/submissions/5eb82173-7e81-4ea9-8c8b-7b8ef4d3810f

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCubeLBPairingIsoBaseChange
import Definitions.hex_0e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LineBundleIsoDescendsFieldToDedekindDomainStatement
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyIdentitiesDescendFieldToDedekind
import Theorems.hex_42.hex_54.Thm_GlobalTheory_CM_lamBC_psum_push
import Theorems.hex_18.hex_ee.Thm_GlobalTheory_CechPicMul_exists_picardGroup
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_48.hex_96.Thm_GlobalTheory_LamCalc_class_cubeLB
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_LamCalc_cubeLB_isLB
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_LamCalc_lbIso_of_lamEq
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_47.hex_33.Thm_GlobalTheory_T_lineBundleIso_descends_field_to_dedekindDomain
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.FamDescent
namespace GlobalTheory.FamDescent
theorem _root_.solution {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k] (f : R →+* k)
    (hf : Function.Injective f) {X Y A B : Over (Sp R)} {X' Y' A' B' : Over (Sp k)} [GrpObj X] [GrpObj Y]
    [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] [GrpObj A'] [IsCommMonObj A'] [GrpObj B'] [IsCommMonObj B']
    (hX : IsAbelianScheme X) (hY : IsAbelianScheme Y)
    {x : X'.left ⟶ X.left} {y : Y'.left ⟶ Y.left} {a : A'.left ⟶ A.left} {b : B'.left ⟶ B.left}
    (hx : IsPullback x X'.hom X.hom (spMap f)) (hy : IsPullback y Y'.hom Y.hom (spMap f))
    (hA : IsGrpPullback A' A (spMap f) a) (hB : IsGrpPullback B' B (spMap f) b)
    {L : LB A.left} {M : LB B.left} {L' : LB A'.left} {M' : LB B'.left}
    (hL : L.IsLB) (hM : M.IsLB) (hL' : L'.IsLB) (hM' : M'.IsLB) (iL : LBIso (L.pull a) L') (iM : LBIso (M.pull b) M')
    {f₁ : X ⟶ A} {f₂ : Y ⟶ A} {g₁ : X ⟶ B} {g₂ : Y ⟶ B} [IsMonHom f₁] [IsMonHom f₂] [IsMonHom g₁] [IsMonHom g₂]
    {f₁' : X' ⟶ A'} {f₂' : Y' ⟶ A'} {g₁' : X' ⟶ B'} {g₂' : Y' ⟶ B'}
    (e₁ : f₁'.left ≫ a = x ≫ f₁.left) (e₂ : f₂'.left ≫ a = y ≫ f₂.left)
    (e₃ : g₁'.left ≫ b = x ≫ g₁.left) (e₄ : g₂'.left ≫ b = y ≫ g₂.left)
    (H : LamEq L' f₁' f₂' M' g₁' g₂') : LamEq L f₁ f₂ M g₁ g₂ := by
  obtain ⟨Pic, _, cl, pl, hiso, -, -, hcomp, hlin, -⟩ := CechPicMul.exists_picardGroup
  have hpull : ∀ {U V : Scheme.{0}} (N : LB U), N.IsLB → ∀ g : V ⟶ U, (N.pull g).IsLB ∧ cl (N.pull g) = pl g (cl N) :=
    fun N hN g => ⟨(hlin _ _ N hN _ _ _).1, (hlin _ _ N hN _ _ _).2.trans (by simp)⟩
  let π := pullback.fst (X ⊗ Y).hom (spMap f)
  let p := pullback.snd (X ⊗ Y).hom (spMap f)
  have hπ : π ≫ (X ⊗ Y).hom = p ≫ spMap f := pullback.condition
  let u : Over.mk p ⟶ X' := Over.homMk (hx.lift (π ≫ (fst X Y).left) p (by rw [Category.assoc, Over.w, hπ]))
    (hx.lift_snd _ _ _)
  let v : Over.mk p ⟶ Y' := Over.homMk (hy.lift (π ≫ (snd X Y).left) p (by rw [Category.assoc, Over.w, hπ]))
    (hy.lift_snd _ _ _)
  have hu : u.left ≫ x = π ≫ (fst X Y).left := hx.lift_fst _ _ _
  have hv : v.left ≫ y = π ≫ (snd X Y).left := hy.lift_fst _ _ _
  let U : Over.mk ((Over.mk p).hom ≫ spMap f) ⟶ X ⊗ Y := Over.homMk π hπ
  have gen : ∀ {C : Over (Sp R)} {C' : Over (Sp k)} [GrpObj C] [GrpObj C'] {c : C'.left ⟶ C.left}
      (hC : IsGrpPullback C' C (spMap f) c) {N : LB C.left} {N' : LB C'.left}, N.IsLB → N'.IsLB →
      LBIso (N.pull c) N' → ∀ (s : X ⟶ C) (t : Y ⟶ C) (s' : X' ⟶ C') (t' : Y' ⟶ C'),
      s'.left ≫ c = x ≫ s.left → t'.left ≫ c = y ≫ t.left →
      cl ((cubeLB C ![fst X Y ≫ s, snd X Y ≫ t] N).pull π) = cl (cubeLB C' ![u ≫ s', v ≫ t'] N') := by
    intro C C' _ _ c hC N N' hN hN' iN s t s' t' hs ht
    have e : pl c (cl N) = cl N' := (hpull N hN c).2.symm.trans ((hiso _ _ _ (hpull N hN c).1 hN').2 iN)
    refine (hpull _ (LamCalc.cubeLB_isLB hN _) π).2.trans ?_
    refine (congrArg (pl π) (hlin _ _ N hN _ _ _).2).trans (Eq.trans ?_ (hlin _ _ N' hN' _ _ _).2.symm)
    rw [map_prod]
    refine Finset.prod_congr rfl fun I _ => ?_
    rw [map_zpow, ← hcomp, ← e, ← hcomp]
    refine congrArg (fun z => pl z (cl N) ^ _) (Eq.symm ?_)
    refine lamBC_psum_push hC _ _ U (fun i => ?_) I.down
    fin_cases i
    · refine Over.OverMorphism.ext ?_
      show (u.left ≫ s'.left) ≫ c = π ≫ (fst X Y).left ≫ s.left
      rw [Category.assoc, hs, ← Category.assoc, hu, Category.assoc]
    · refine Over.OverMorphism.ext ?_
      show (v.left ≫ t'.left) ≫ c = π ≫ (snd X Y).left ≫ t.left
      rw [Category.assoc, ht, ← Category.assoc, hv, Category.assoc]
  have zero : ∀ {C : Over (Sp R)} [GrpObj C] [IsCommMonObj C] {N : LB C.left}, N.IsLB →
      ∀ (s : X ⟶ C) (t : Y ⟶ C), IsMonHom s → IsMonHom t →
      cl ((cubeLB C ![fst X Y ≫ s, snd X Y ≫ t] N).pull (eSec (X ⊗ Y))) = 1 := by
    intro C _ _ N hN s t _ _
    refine (hpull _ (LamCalc.cubeLB_isLB hN _) _).2.trans ?_
    rw [LamCalc.class_cubeLB cl (fun z => pl z (cl N)) (fun I _ φ ε => (hlin _ _ N hN I φ ε).2)]
    have w : ∀ z : X ⊗ Y ⟶ C, η[X ⊗ Y] ≫ z = 1 →
        pl (eSec (X ⊗ Y)) (pl z.left (cl N)) = pl (1 : 𝟙_ (Over (Sp R)) ⟶ C).left (cl N) := fun z hz => by
      rw [← hcomp, ← hz]; rfl
    have o : (1 : 𝟙_ (Over (Sp R)) ⟶ C) = η[C] := by simp [Hom.one_def]
    have h₁ : η[X ⊗ Y] ≫ fst X Y ≫ s = 1 := by rw [o]; exact IsMonHom.one_hom _
    have h₂ : η[X ⊗ Y] ≫ snd X Y ≫ t = 1 := by rw [o]; exact IsMonHom.one_hom _
    simp only [map_mul, map_inv]
    rw [w _ h₁, w _ h₂, w 1 (MonObj.comp_one _), w _ (by rw [MonObj.comp_mul, h₁, h₂, _root_.mul_one])]
    simp
  have cL := LamCalc.cubeLB_isLB hL ![fst X Y ≫ f₁, snd X Y ≫ f₂]
  have cM := LamCalc.cubeLB_isLB hM ![fst X Y ≫ g₁, snd X Y ≫ g₂]
  refine GlobalTheory.T.lineBundleIso_descends_field_to_dedekindDomain R k f hf (X ⊗ Y) (AbelianSchemeGerms.isAbelianScheme_tensor X Y hX hY) _ π p (IsPullback.of_hasPullback _ _)
    _ _ cL cM ?_ ?_
  · exact (hiso _ _ _ (hpull _ cL _).1 (hpull _ cM _).1).1
      ((zero hL f₁ f₂ ‹_› ‹_›).trans (zero hM g₁ g₂ ‹_› ‹_›).symm)
  · refine (hiso _ _ _ (hpull _ cL _).1 (hpull _ cM _).1).1
      ((gen hA hL hL' iL _ _ _ _ e₁ e₂).trans (Eq.trans ?_ (gen hB hM hM' iM _ _ _ _ e₃ e₄).symm))
    exact (hiso _ _ _ (LamCalc.cubeLB_isLB hL' _) (LamCalc.cubeLB_isLB hM' _)).2 (LamCalc.lbIso_of_lamEq H u v)
end GlobalTheory.FamDescent
