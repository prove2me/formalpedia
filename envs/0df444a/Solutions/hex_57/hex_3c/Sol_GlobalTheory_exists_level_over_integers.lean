-- Prove2me | solution 1 for GlobalTheory.exists_level_over_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:31.583475+00:00
-- url     : https://prove2.me/submissions/1ccd6432-93c5-4cf9-9c50-bf0ac48687b1

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLevelOverIntegers
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_ee.hex_d1.Thm_GlobalTheory_nonempty_level_of_isAlgClosed
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_c9.hex_d0.Thm_P2M_GlobalTheory_SymLiftOdd_comp_pow__fae19791c0f2
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp unitOn omegaStd IsGrpPullback LBIso pushPt)
private theorem levInt_bij {O C : Type} [CommRing O] [Field C] [Algebra O C]
    {v : Valuation C NNReal} (hv : v.Integers O) (X : Over (Sp O)) [IsProper X.hom]
    (e : Over.mk (Geo.Tor.spMap (algebraMap O C)) ⟶ 𝟙_ (Over (Sp O))) :
    Function.Bijective fun x : 𝟙_ (Over (Sp O)) ⟶ X => e ≫ x := by
  have hinj := hv.hom_inj
  have : IsDomain O := hinj.isDomain
  have : ValuationRing O := ValuationRing.of_integers v hv
  have : IsFractionRing O C := hv.isFractionRing
  have hex : ValuativeCriterion.Existence X.hom := by
    have hu : UniversallyClosed X.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hu
    exact hu.1
  have huq : ValuativeCriterion.Uniqueness X.hom := IsSeparated.valuativeCriterion X.hom
  have he : e.left = Geo.Tor.spMap (algebraMap O C) := by
    have hw := Over.w e
    simpa using hw
  have hsec : ∀ x : 𝟙_ (Over (Sp O)) ⟶ X, x.left ≫ X.hom = 𝟙 _ := by
    intro x
    exact Over.w x
  constructor
  · intro x y hxy
    have hxy' : (e ≫ x).left = (e ≫ y).left := congrArg CommaMorphism.left hxy
    let S : ValuativeCommSq X.hom :=
      { R := O, K := C, i₁ := (e ≫ x).left, i₂ := 𝟙 _,
        commSq := ⟨by simp [Over.comp_left, hsec x, he]⟩ }
    have hsub := huq S
    let lx : S.commSq.LiftStruct :=
      { l := x.left, fac_left := by simp [S, Over.comp_left, he], fac_right := hsec x }
    let ly : S.commSq.LiftStruct :=
      { l := y.left, fac_left := by simp [S, hxy', Over.comp_left, he], fac_right := hsec y }
    have hl : lx = ly := Subsingleton.elim _ _
    ext
    exact congrArg CommSq.LiftStruct.l hl
  · intro z
    let S : ValuativeCommSq X.hom :=
      { R := O, K := C, i₁ := z.left, i₂ := 𝟙 _,
        commSq := ⟨by simp⟩ }
    have hl := hex S
    refine ⟨Over.homMk S.commSq.lift S.commSq.fac_right, ?_⟩
    ext
    simp only [Over.comp_left, Over.homMk_left, he]
    exact S.commSq.fac_left
private theorem bijective_comp_of_isProper_integers {O C : Type} [CommRing O] [Field C] [Algebra O C]
    {v : Valuation C NNReal} (hv : v.Integers O) (X : Over (Sp O)) [IsProper X.hom]
    (g : Sp C ⟶ Sp O) (hg : g = Geo.Tor.spMap (algebraMap O C)) (e : Over.mk g ⟶ 𝟙_ (Over (Sp O))) :
    Function.Bijective fun x : 𝟙_ (Over (Sp O)) ⟶ X => e ≫ x := by
  subst hg
  exact levInt_bij hv X e
private theorem levInt_secHom {O C : Type} [CommRing O] [Field C] [Algebra O C]
    {v : Valuation C NNReal} (hv : v.Integers O) {Q : Out.PolAV (Sp O)}
    {Q' : Out.PolAV (Sp C)} {ψ : Q'.A.left ⟶ Q.A.left}
    (H : IsGrpPullback Q'.A Q.A (Geo.Tor.spMap (algebraMap O C)) ψ) (hw' : LBIso Q'.L (Q.L.pull ψ)) :
    ∃ ρ : (𝟙_ (Over (Sp O)) ⟶ Q.A) →* (𝟙_ (Over (Sp C)) ⟶ Q'.A), Function.Bijective ρ ∧
      ∀ (n : ℕ) x y (u : Oˣ), x ^ n = 1 → y ^ n = 1 →
        Out.WeilIs Q'.A Q'.L n (ρ x) (ρ y) (unitOn (Units.map (algebraMap O C).toMonoidHom u)) →
        Out.WeilIs Q.A Q.L n x y (unitOn u) := by
  have p1 : ∀ (x y : 𝟙_ (Over (Sp O)) ⟶ Q.A) (Z : Over (Sp O)) (f : Z ⟶ 𝟙_ (Over (Sp O))),
      f ≫ (x * y) = f ≫ x * f ≫ y := fun x y _ f => comp_mul f x y
  have p2 : ∀ (x : 𝟙_ (Over (Sp O)) ⟶ Q.A) (Z : Over (Sp O)) (f : Z ⟶ 𝟙_ (Over (Sp O))) (n : ℕ),
      f ≫ (x ^ n) = (f ≫ x) ^ n := fun x _ f n => SymLiftOdd.comp_pow' f x n
  have hprop : IsProper Q.A.hom := by
    exact Q.isAb.proper
  have hcomm : IsCommMonObj Q.A := Q.isAb.comm
  have hsecO : ∀ x : 𝟙_ (Over (Sp O)) ⟶ Q.A, x.left ≫ Q.A.hom = 𝟙 _ := fun x => Over.w x
  have hsecC : ∀ x : 𝟙_ (Over (Sp C)) ⟶ Q'.A, x.left ≫ Q'.A.hom = 𝟙 _ := fun x => Over.w x
  let f := Geo.Tor.spMap (algebraMap O C)
  let e : Over.mk ((𝟙_ (Over (Sp C))).hom ≫ f) ⟶ 𝟙_ (Over (Sp O)) := toUnit _
  have he : e.left = f := by
    have hw := Over.w e
    simpa using hw
  let r : (𝟙_ (Over (Sp O)) ⟶ Q.A) → (𝟙_ (Over (Sp C)) ⟶ Q'.A) := fun x =>
    Over.homMk (H.1.lift (f ≫ x.left) (𝟙 _) (by rw [Category.assoc, hsecO x]; simp [f])) (H.1.lift_snd _ _ _)
  have hr : ∀ x, (r x).left ≫ ψ = (e ≫ x).left := by
    intro x
    simp [r, he]
  have hext : ∀ a b : 𝟙_ (Over (Sp C)) ⟶ Q'.A, a.left ≫ ψ = b.left ≫ ψ → a = b := by
    intro a b hab
    ext
    exact H.1.hom_ext hab (by rw [hsecC a, hsecC b])
  have hmul : ∀ x y, r (x * y) = r x * r y := by
    intro x y
    apply hext
    rw [hr, p1]
    exact H.2 _ (r x) (r y) (e ≫ x) (e ≫ y) (hr x).symm (hr y).symm
  have hbij := bijective_comp_of_isProper_integers hv Q.A _ (by simp [f]) e
  refine ⟨MonoidHom.mk' r hmul, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply hbij.1
    have hxy' : (r x).left ≫ ψ = (r y).left ≫ ψ := by
      have := congrArg (fun a : 𝟙_ (Over (Sp C)) ⟶ Q'.A => a.left ≫ ψ) hxy
      simpa using this
    rw [hr, hr] at hxy'
    ext
    exact hxy'
  · intro s
    obtain ⟨x, hx⟩ := hbij.2 (Over.homMk (s.left ≫ ψ) (by
      show (s.left ≫ ψ) ≫ Q.A.hom = (𝟙_ (Over (Sp C))).hom ≫ f
      rw [Category.assoc, H.1.w, ← Category.assoc, hsecC s]
      rfl))
    refine ⟨x, hext _ _ ?_⟩
    simp only at hx
    rw [MonoidHom.mk'_apply, hr, hx]
    rfl
  · intro n x y u hx hy hW
    have hW' : Out.WeilIs Q.A Q.L n (e ≫ x) (e ≫ y)
        (Geo.Tor.unitOn (Units.map (algebraMap O C).toMonoidHom u)) :=
      (GlobalTheory.weilIs_grpPullback_of_comm _ _ Q.A Q'.A f ψ Q.L Q'.L Q.isLB Q'.isLB H hw' _ n (r x) (r y)
        (e ≫ x) (e ≫ y) _ (hr x).symm (hr y).symm).1 hW
    obtain ⟨c, hc, -⟩ := GlobalTheory.LevelCompare.weil_existsUnique Q n x y hx hy
    have hc' := (GlobalTheory.LevelCompare.weil_skew_natural Q n (𝟙_ _)).2 _ e x y c hc
    have hx' : (e ≫ x) ^ n = 1 := by rw [← p2, hx]; simp
    have hy' : (e ≫ y) ^ n = 1 := by rw [← p2, hy]; simp
    obtain ⟨c2, -, hu⟩ := GlobalTheory.LevelCompare.weil_existsUnique Q n (e ≫ x) (e ≫ y) hx' hy'
    have h1 := (hu _ hW').trans (hu _ hc').symm
    have key : ∀ a : O, e.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom a) =
        (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (algebraMap O C a) := by
      intro a
      rw [he]
      have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O C))
      exact (congrArg (fun k => k.hom a) this).symm
    have hmapu : Units.map e.left.appTop.hom.toMonoidHom (Geo.Tor.unitOn u) =
        Geo.Tor.unitOn (Units.map (algebraMap O C).toMonoidHom u) := by
      ext
      simp only [Geo.Tor.unitOn, Units.coe_map]
      exact key u
    have hinjA : Function.Injective e.left.appTop.hom := by
      intro a b hab
      obtain ⟨a', rfl⟩ : ∃ a', (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom a' = a :=
        ⟨(Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom a, by simp⟩
      obtain ⟨b', rfl⟩ : ∃ b', (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom b' = b :=
        ⟨(Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom b, by simp⟩
      rw [key, key] at hab
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom hab
      simp at this
      rw [hv.hom_inj this]
    have hcu : c = Geo.Tor.unitOn u :=
      Units.map_injective (f := e.left.appTop.hom.toMonoidHom) hinjA (by rw [hmapu]; exact h1.symm)
    rw [← hcu]
    exact hc
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp unitOn omegaStd IsGrpPullback LBIso pushPt)
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (T : Type) [CommRing T] [IsNoetherianRing T] (P₀ : Out.PolAV (Geo.Tor.Sp T)) (io : T →+* O) (P : Out.PolAV (Geo.Tor.Sp O)) (φ : P.A.left ⟶ P₀.A.left), Geo.Tor.IsGrpPullback P.A P₀.A (Geo.Tor.spMap io) φ → Geo.Tor.LBIso P.L (P₀.L.pull φ) → P.g = P₀.g → ∀ (h M : ℕ) (ze : Oˣ), P.g = h → IsUnit (M : O) → IsPrimitiveRoot (algebraMap O C ze) M → ∃ lev : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Geo.Tor.Sp O)) ⟶ P.A), (∀ x y, lev (x + y) = lev x * lev y) ∧ (∀ x, lev x ^ M = 1) ∧ ∀ x y, Out.WeilIs P.A P.L M (lev x) (lev y) (Geo.Tor.unitOn (ze ^ Geo.Tor.omegaStd x y)) := by
  intro p _ C _ _ _ v O _ _ hv _ _ T _ _ P₀ io P φ hφ hL hg h M ze hh hM hze
  obtain ⟨Q', g, hpb, hgg, hmul, t, ht⟩ :=
    (polBaseChange_holds : Out.PolBaseChangeSt) _ _ (Geo.Tor.spMap (algebraMap O C)) P
  have hGP : Geo.Tor.IsGrpPullback Q'.A P.A (Geo.Tor.spMap (algebraMap O C)) g := by
    refine ⟨hpb, ?_⟩
    intro T' x y x₀ y₀ hx hy
    have ex : ∀ (z : T' ⟶ Q'.A) (z₀ : Over.mk (T'.hom ≫ Geo.Tor.spMap (algebraMap O C)) ⟶ P.A),
        z₀.left = z.left ≫ g → z₀ = Out.toBase hpb.w z := by
      intro z z₀ hz
      ext
      rw [hz]
      unfold Out.toBase
      simp
    rw [ex x x₀ hx, ex y y₀ hy, ← hmul]
    unfold Out.toBase
    simp
  have hLB : Geo.Tor.LBIso Q'.L (P.L.pull g) := Geo.Tor.LBIso.symm ⟨t, ht⟩
  have hOnt : Nontrivial O := (algebraMap O C).domain_nontrivial
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
  have hNZ : NeZero M := ⟨hM0⟩
  have hMC : (M : C) ≠ 0 := by simpa using (hM.map (algebraMap O C)).ne_zero
  let zeC : Cˣ := Units.map (algebraMap O C).toMonoidHom ze
  have hzeC : IsPrimitiveRoot zeC M := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa [zeC] using hze
  obtain ⟨ℓ⟩ := GlobalTheory.nonempty_level_of_isAlgClosed C Q' M zeC hMC hzeC
  obtain ⟨ρ, hρ, hW⟩ := levInt_secHom hv hGP hLB
  let E := MulEquiv.ofBijective ρ hρ
  have hg' : Q'.g = h := hgg.trans hh
  let σ : Fin Q'.g ⊕ Fin Q'.g ≃ Fin h ⊕ Fin h := Equiv.sumCongr (finCongr hg') (finCongr hg')
  let levC : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Geo.Tor.Sp C)) ⟶ Q'.A) := fun x =>
    GlobalTheory.LevelCompare.homOfBasis ℓ (Multiplicative.ofAdd (IndefiniteRowSideFullHecke.LevelStructureForms.reduce M (x ∘ σ)))
  have hω : ∀ x y : Fin h ⊕ Fin h → ℤ,
      IndefiniteRowSideFullHecke.LevelStructureForms.stdForm (x ∘ σ) (y ∘ σ) = Geo.Tor.omegaStd x y := by
    intro x y
    unfold IndefiniteRowSideFullHecke.LevelStructureForms.stdForm Geo.Tor.omegaStd
    exact Equiv.sum_comp (finCongr hg')
      (fun j => x (Sum.inl j) * y (Sum.inr j) - x (Sum.inr j) * y (Sum.inl j))
  have hpow : ∀ x, levC x ^ M = 1 := fun x => GlobalTheory.LevelCompare.hom_pow _ _
  have h1 : ∀ z, ρ (E.symm z) = z := fun z => E.apply_symm_apply z
  refine ⟨fun x => E.symm (levC x), ?_, ?_, ?_⟩
  · intro x y
    show E.symm (levC (x + y)) = E.symm (levC x) * E.symm (levC y)
    simp only [levC]
    rw [show (x + y) ∘ σ = x ∘ σ + y ∘ σ from rfl, GlobalTheory.LevelCompare.reduce_add, ofAdd_add, map_mul,
      map_mul]
  · intro x
    show E.symm (levC x) ^ M = 1
    rw [← map_pow, hpow, map_one]
  · intro x y
    apply hW M _ _ (ze ^ Geo.Tor.omegaStd x y)
    · rw [← map_pow, hpow, map_one]
    · rw [← map_pow, hpow, map_one]
    · rw [h1, h1]
      have hp := GlobalTheory.LevelCompare.pairing_of_basis ℓ (x ∘ σ) (y ∘ σ)
      rw [hω] at hp
      convert hp using 1
      simp only [Geo.Tor.unitOn, zeC, map_zpow]
end GlobalTheory
