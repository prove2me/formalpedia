-- Prove2me | solution 1 for GlobalTheory.EtC.KumUnit.kum_connect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T01:51:24.351153+00:00
-- url     : https://prove2.me/submissions/3a173235-eb93-4669-9dfe-1578a580882b

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUniqueStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummerStatement
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnityStatement
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerConnectingUnitClassEqKummerClass
import Theorems.hex_1a.hex_09.Thm_GlobalTheory_EtC_KumUnit_sec_eq_zero_of_isZero
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_EtC_KumUnit_isZero_res_neg
import Theorems.hex_01.hex_f6.Thm_GlobalTheory_EtC_KumUnit_ev_comp_ofHom
import Theorems.hex_26.hex_0e.Thm_GlobalTheory_EtC_KumUnit_ev_zero_comp
import Theorems.hex_21.hex_c5.Thm_P2M_GlobalTheory_EtC_KumUnit_res__d_9fa1ce131bb3
import Theorems.hex_0a.hex_c0.Thm_GlobalTheory_EtC_KumUnit_exists_etaleCochain_constant_zeroSimplices
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_EtC_KumUnit_etaleCochainEval_delta_zeroSimplex
import Theorems.hex_6b.hex_c4.Thm_GlobalTheory_EtC_KumUnit_etaleCochainEval_delta_succ_of_vanishing
import Theorems.hex_57.hex_b5.Thm_GlobalTheory_EtC_KumUnit_res_comp
import Theorems.hex_e8.hex_31.Thm_GlobalTheory_EtC_KumUnit_res_id
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_EtC_KumUnit_ev_zero_comp0
import Theorems.hex_70.hex_df.Thm_GlobalTheory_EtC_KumUnit_glue_family
import Theorems.hex_d2.hex_f1.Thm_GlobalTheory_EtC_ClsSpec_ev_zero
import Theorems.hex_06.hex_56.Thm_GlobalTheory_EtC_ClsSpec_glue_family
import Theorems.hex_aa.hex_37.Thm_GlobalTheory_EtC_ClsSpec_map_res
import Theorems.hex_e3.hex_52.Thm_GlobalTheory_EtC_ClsSpec_res_comp
import Theorems.hex_e6.hex_55.Thm_GlobalTheory_EtC_ClsSpec_res_id
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_EtC_CupSpec_ev_zero
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_a6.hex_95.Thm_GlobalTheory_EtC_DescLoc_key
import Theorems.hex_5c.hex_94.Thm_GlobalTheory_EtC_KumRoots_res_comp
import Theorems.hex_27.hex_14.Thm_GlobalTheory_EtC_SecGlueLoc_res_comp
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_EtC_Stair_map_res
import Theorems.hex_7d.hex_5d.Thm_GlobalTheory_EtC_Stair_res_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_EtC_TensZero_sec_eq_zero_of_isZero
import Theorems.hex_68.hex_3a.Thm_GlobalTheory_EtC_Tens_res_comp
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_EtC_TwMulInj_map_res
import Theorems.hex_39.hex_db.Thm_GlobalTheory_EtC_TwMulInj_res_comp
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_EtC_TwMulSurj_res_comp
import Theorems.hex_36.hex_1c.Thm_GlobalTheory_EtC_cup_op_spec
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
import Theorems.hex_8e.hex_fa.Thm_GlobalTheory_T_kummerClassOfUnit_cocycle_natural_additive
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_TwSec_res_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumUnit
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.KumUnit
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm) (h0 : κ ≫ ((q : ℤ) • 𝟙 Gm) = 0), Mono κ →
  (∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (u : (Γ(U, ⊤))ˣ), (u : Γ(U, ⊤)) = ζ.1 → Sec.map κ (show Sec ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) U from twGen 1 ζ) = unitSec u) →
  (∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ b : Sec Gm U, Sec.map ((q : ℤ) • 𝟙 Gm) b = 0 → ∃ a, Sec.map κ a = b) →
  (∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ b : Sec Gm U, Loc U fun V g => ∃ c : Sec Gm V, Sec.map ((q : ℤ) • 𝟙 Gm) c = Sec.res g b) →
  (∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Bijective (Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (U := U))) →
  ∀ (z : Cocycle (res ℤ (cokernel κ)) (res ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1))) 1) (s : ℤˣ),
  (∀ (φ : Gm ⟶ (res ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1))).X 0) (ψ : cokernel κ ⟶ (res ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1))).X 1),
      κ ≫ φ = resι ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) → cokernel.π κ ≫ ψ = φ ≫ (res ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1))).d 0 1 →
      ∀ w : Cocycle (sgl (cokernel κ)) (res ℤ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1))) 1, sglι (cokernel κ) ≫ w.1.v 0 1 (zero_add 1) = ψ →
        CohomologyClass.mk (zcomp (Cocycle.ofHom (resAug (cokernel κ))) z (zero_add 1)) = s • CohomologyClass.mk w) →
  ∀ (X : Scheme.{0}) (u : (Γ(X, ⊤))ˣ) (c : Sec (cokernel κ) X), IsUnit (q : Γ(X, ⊤)) →
    Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) c = unitSec u →
    HK.ext ℤ _ z 0 (0 + 1) rfl (secClass (cokernel κ) c) = s • restrH (Int.castRingHom (ZMod q)) (sch.obj X) (tw q 1) (0 + 1) (kum q u) := by
  intro q _ κ h0 hmono h2 h3 h4 h5 z s hz X u c hq hc
  have hφ : κ ≫ Injective.factorThru (resι ℤ (Tz q)) κ = resι ℤ (Tz q) := Injective.comp_factorThru _ _
  set φ := Injective.factorThru (resι ℤ (Tz q)) κ with hφdef
  have hφd : κ ≫ (φ ≫ (res ℤ (Tz q)).d 0 1) = 0 := by rw [← Category.assoc, hφ, resι_d]
  set ψ := cokernel.desc κ (φ ≫ (res ℤ (Tz q)).d 0 1) hφd with hψdef
  have hψ : cokernel.π κ ≫ ψ = φ ≫ (res ℤ (Tz q)).d 0 1 := cokernel.π_desc _ _ _
  have hψd : ψ ≫ (res ℤ (Tz q)).d 1 2 = 0 := by
    rw [← cancel_epi (cokernel.π κ), ← Category.assoc, hψ, Category.assoc, HomologicalComplex.d_comp_d, comp_zero, comp_zero]
  have hsd : ∀ i j : ℤ, (sgl (cokernel κ)).d i j = 0 := fun i j => by simp [sgl]
  obtain ⟨w, hw⟩ : ∃ w : Cocycle (sgl (cokernel κ)) (res ℤ (Tz q)) 1, sglι (cokernel κ) ≫ w.1.v 0 1 (zero_add 1) = ψ := by
    refine ⟨Cocycle.mk (Cochain.single (p := 0) (q := 1)
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (cokernel κ)).hom ≫ ψ) 1) 2 rfl ?_, ?_⟩
    · refine Cochain.ext _ _ (fun p r hpr => ?_)
      refine (δ_v 1 2 rfl _ p r hpr (p + 1) (p + 1) (by omega) rfl).trans ?_
      rw [hsd, zero_comp, smul_zero, add_zero, Cochain.zero_v]
      by_cases hp : p = 0
      · subst hp
        obtain rfl : r = 2 := by omega
        erw [Cochain.single_v]
        change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (cokernel κ)).hom ≫ ψ) ≫ (res ℤ (Tz q)).d 1 2 = 0
        exact (Category.assoc _ _ _).trans ((congrArg _ hψd).trans comp_zero)
      · erw [Cochain.single_v_eq_zero _ _ _ _ _ hp]
        rw [zero_comp]
    · change _ ≫ (Cochain.single _ 1).v 0 1 _ = ψ
      erw [Cochain.single_v]
      exact Iso.inv_hom_id_assoc _ _
  have hzw := hz φ ψ hφ hψ w hw
  obtain ⟨a, ha0, haS⟩ := exists_etaleCochain_constant_zeroSimplices (R := ℤ) (X := X) (I := sgl (cokernel κ)) (n := 0)
    (fun U x => Sec.res x (Sec.map (sglι (cokernel κ)) c)) (fun V U g x => res_comp g x _)
  have hδa : δ 0 1 a = 0 := by
    refine ev_ext _ _ fun p t ht U x => ?_
    rw [ev_zero]
    cases p with
    | zero =>
      obtain rfl : t = 1 := by omega
      rw [etaleCochainEval_delta_zeroSimplex (zero_add 1) a U x, hsd]
      rfl
    | succ p => exact etaleCochainEval_delta_succ_of_vanishing (zero_add 1) a haS p t ht U x
  let acyc : Cocycle ((chains ℤ).obj (sch.obj X)) (sgl (cokernel κ)) 0 := Cocycle.mk a 1 rfl hδa
  have hex : ∃ cl, ∃ α : Cocycle ((chains ℤ).obj (sch.obj X)) (res ℤ (cokernel κ)) 0, CohomologyClass.mk α = cl ∧
      ev α.1 0 0 (by simp) X (𝟙 X) = Sec.map (resι ℤ (cokernel κ)) c := by
    refine ⟨_, zcomp acyc (Cocycle.ofHom (resAug (cokernel κ))) (add_zero 0), rfl, ?_⟩
    change ev (a.comp (Cochain.ofHom (resAug (cokernel κ))) (add_zero 0)) 0 0 _ X (𝟙 X) = _
    refine (ev_comp_ofHom _ _ _ _ _ _ _).trans ?_
    rw [ha0 X (𝟙 X), res_id]
    rfl
  obtain ⟨α, hα1, hα2⟩ := pick_spec hex
  have hαa : α = zcomp acyc (Cocycle.ofHom (resAug (cokernel κ))) (add_zero 0) := by
    refine Cocycle.ext (ev_ext _ _ fun p t ht U x => ?_)
    cases p with
    | zero =>
      obtain rfl : t = 0 := by omega
      change _ = ev (a.comp (Cochain.ofHom (resAug (cokernel κ))) (add_zero 0)) 0 0 _ U x
      refine Eq.trans ?_ (ev_comp_ofHom _ _ _ _ _ _ _).symm
      rw [ha0 U x]
      have h1 := ev_res α.1 0 0 (by simp) (show U ⟶ X from x) (𝟙 X : Sx (sch.obj X) 0 X)
      rw [hα2] at h1
      have e : (Sx.res (show U ⟶ X from x) (𝟙 X : Sx (sch.obj X) 0 X)) = x := Category.comp_id (show U ⟶ X from x)
      rw [e] at h1
      rw [← h1, map_res]
      rfl
    | succ p =>
      exact (sec_eq_zero_of_isZero (isZero_res_neg _ _ (by omega)) _).trans
        (sec_eq_zero_of_isZero (isZero_res_neg _ _ (by omega)) _).symm
  have hL : HK.ext ℤ _ z 0 (0 + 1) rfl (secClass (cokernel κ) c) = s • CohomologyClass.mk (zcomp acyc w (zero_add 1)) := by
    have hα1' : CohomologyClass.mk α = secClass (cokernel κ) c := hα1
    rw [← hα1', hαa]
    change CohomologyClass.mk (zcomp (zcomp acyc (Cocycle.ofHom (resAug _)) (add_zero 0)) z (zero_add 1)) = _
    have e : zcomp (zcomp acyc (Cocycle.ofHom (resAug (cokernel κ))) (add_zero 0)) z (zero_add 1) =
        zcomp acyc (zcomp (Cocycle.ofHom (resAug _)) z (zero_add 1)) (zero_add 1) :=
      Cocycle.ext (Cochain.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (by omega))
    rw [e]
    change cpre acyc _ 1 1 (zero_add 1) (CohomologyClass.mk (zcomp (Cocycle.ofHom (resAug _)) z (zero_add 1))) = _
    rw [hzw, Units.smul_def, map_zsmul, Units.smul_def]
    rfl
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := (GlobalTheory.T.kummerClassOfUnit_cocycle_natural_additive q).1 X u hq
  obtain ⟨⟨β, hβ⟩, hop⟩ := cup_op_spec.2 (ρz q) (sch.obj X) 1 γ
  have hR : restrH (Int.castRingHom (ZMod q)) (sch.obj X) (tw q 1) (0 + 1) (kum q u) = CohomologyClass.mk β := by
    rw [← hγ]
    exact hop β hβ
  rw [hL, hR]
  congr 1
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ 0 (zero_add 1)]
  obtain ⟨E, hEnat, hEd⟩ := glue_family q κ h0 h2 h4 h5 φ ψ hφ hψ X u c hq hc
    (fun U x => (ρz q).app U 1 (ev γ.1 0 1 (by simp) U x))
    (fun V U h x => by
      rw [(ρz q).nat]
      exact congrArg _ (ev_res γ.1 0 1 _ h (show Sx (sch.obj X) 0 U from x)))
    (fun U x v hv => by
      rw [hγ0 U x v hv, (ρz q).comm])
  obtain ⟨η, hη0, hηS⟩ := exists_etaleCochain_constant_zeroSimplices (R := ℤ) (X := X) (I := res ℤ (Tz q)) (n := 0) E hEnat
  refine ⟨η, ev_ext _ _ fun p t ht U x => ?_⟩
  have hsub : ∀ A B : Cochain ((chains ℤ).obj (sch.obj X)) (res ℤ (Tz q)) 1,
      ev (A - B) p t ht U x = ev A p t ht U x - ev B p t ht U x := fun A B => map_sub (evHom _ 1 p t ht U x) A B
  rw [Cocycle.coe_sub, hsub]
  cases p with
  | zero =>
    obtain rfl : t = 1 := by omega
    rw [etaleCochainEval_delta_zeroSimplex (zero_add 1) η U x, hη0 U x, hEd U x, hβ 0 1 _ U x]
    change _ = ev (a.comp w.1 (zero_add 1)) 0 1 _ U x - _
    have key : Sec.map (w.1.v 0 1 (zero_add 1)) (Sec.res x (Sec.map (sglι (cokernel κ)) c)) = Sec.res x (Sec.map ψ c) := by
      refine (map_res (w.1.v 0 1 (zero_add 1)) (show U ⟶ X from x) (Sec.map (sglι (cokernel κ)) c)).symm.trans ?_
      rw [← hw]
      rfl
    congr 1
    exact (((ev_zero_comp0 a w.1 U x).trans (congrArg _ (ha0 U x))).trans key).symm
  | succ p =>
    rw [etaleCochainEval_delta_succ_of_vanishing (zero_add 1) η hηS p t ht U x]
    change 0 = ev (a.comp w.1 (zero_add 1)) (p + 1) t ht U x - _
    rw [ev_zero_comp, haS p _ _ U x, hβ]
    cases p with
    | zero =>
      obtain rfl : t = 0 := by omega
      rw [hγ1 U x]
      simp
    | succ p =>
      rw [sec_eq_zero_of_isZero (isZero_res_neg _ t (by omega)) (ev γ.1 _ t _ U x)]
      simp
end GlobalTheory.EtC.KumUnit
