-- Prove2me | solution 1 for GlobalTheory.ObjTheta.exists_tObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:03:10.091782+00:00
-- url     : https://prove2.me/submissions/b0c42c4e-597b-4112-9e7f-a7d6203d1bc6

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Theorems.hex_c0.hex_65.Thm_GlobalTheory_ObjTheta_ev_pow
import Theorems.hex_8c.hex_76.Thm_GlobalTheory_ObjTheta_existsUnique_label
import Theorems.hex_c9.hex_05.Thm_GlobalTheory_ObjTheta_root_ext
import Theorems.hex_3c.hex_ee.Thm_GlobalTheory_ObjTheta_exists_weilIs_root
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_ObjTheta_map_unitS
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0d.hex_ef.Thm_GlobalTheory_ZM_finrank_int_lattice
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ObjTheta
namespace GlobalTheory.ObjTheta
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) (a : J → 𝓞 E) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La) (l : Level H) (B o : Type) [CommRing B] [CommRing o] (bB : Base l B) (b : TBase o l.A) (ρ : o) (j : o →+* B) (S : Scheme.{0}) (s : S ⟶ Sp B) (ob : Obj D l bB s), IsSympBasis D bas → j ρ = bB.ρ → j (b.ζ : o) = bB.ζ → ∃ t : TObj g l.A J b (s ≫ spMap j), ObjUnder ob a bas t ∧ IsPEL D a bas ρ t ob.t := by
  intro hL _ E _ _ _ H D g J a bas l B o _ _ bB b ρ j S s ob hbas hρ hζ
  have hG := hL.globalFns
  have hg : Module.finrank ℚ E / 2 * (D.p + D.q) = g := by
    have h₁ := finrank_int_lattice D
    have h₂ := bas.finrank_eq
    rw [Module.finrank_fin_fun] at h₂
    omega
  let pt : Fin (2 * g) → (Out.baseOver S ⟶ ob.t.G) := fun i => toUnit _ ≫ ob.etaA (bas (Pi.single i 1))
  have hpt : ∀ (T : Over S) (f : T ⟶ Out.baseOver S) (i), f ≫ pt i = toUnit T ≫ ob.etaA (bas (Pi.single i 1)) :=
    fun T f i => by rw [← Category.assoc, comp_toUnit]
  have tors : ∀ i, pt i ^ l.A = 1 := fun i => by
    rw [← MonObj.comp_pow, ev_pow ob.etaA ob.etaA_add, ob.etaA_ker, MonObj.comp_one]
  have hβ : ∀ (K : Type) [Field K] (x : Sp K ⟶ S), x ≫ s = spMap (Spec.preimage (x ≫ s)).hom :=
    fun K _ x => (Spec.map_preimage (x ≫ s)).symm
  have hiso : LBIso ob.t.PP.L (ob.t.PP.L.pull (𝟙 ob.t.G.left)) :=
    (PolBaseChange.lbIso_refl ob.t.PP.isLB).chartPull (chartPullId _) (chartPullPull _ _ _ rfl)
  refine ⟨{ A := ob.t.G
            ab := ObjDim.isAbelianScheme ob
            dim := hg ▸ ObjDim.smoothOfRelativeDimension ob
            L := ob.t.PP.L
            isLB := ob.t.PP.isLB
            rigid := ObjDim.rigidified
            sym := ObjDim.sym
            ample := ob.ample
            ktriv := ob.ktriv
            pt := pt
            torsion := tors
            bij := fun K _ _ x y hy => ?_
            pairing := fun i i' => ?_
            act := fun c => ob.t.act.act (a c)
            hom := fun c => ob.t.act.hom (a c) },
    ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 ob.t.G)), hiso,
      fun c => (Category.comp_id _).trans (Category.id_comp _).symm, fun i => ?_⟩,
    ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 ob.t.G)), hiso,
      fun c => (Category.comp_id _).trans (Category.id_comp _).symm, fun K _ _ _ x β hx => ?_⟩⟩
  · obtain ⟨-, I, -, hI, -⟩ := ob.geom K x _ (hβ K x)
    simp only [hpt, hI]
    exact existsUnique_label l.A_pos (I.ev l.A) (I.add l.A) (I.ker l.A l.A_pos) bas ((I.onto l.A l.A_pos y).1 hy)
  · obtain ⟨c, hc, hcn⟩ := exists_weilIs_root hG (Obj.toPolAV ob) ob.t.cub.t ob.t.cub.isGen l.A (tors i) (tors i')
    have hu : IsUnit ((l.A : ℕ) : Γ(S, ⊤)) := by
      simpa using ((bB.unit l.A l.A_pos).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).map s.appTop.hom
    have hz : unitS (s ≫ spMap j) b.ζ ^ l.A = 1 := by
      have e := map_unitS (spMap j) (𝟙 _) j (Category.id_comp _) b.ζ
      have e₀ : Units.map j.toMonoidHom b.ζ ^ l.A = 1 := Units.ext (by
        show j b.ζ ^ l.A = 1
        rw [hζ, bB.ζ_prim.pow_eq_one])
      have e₁ : unitS (s ≫ spMap j) b.ζ = Units.map s.appTop.hom.toMonoidHom (unitOn (Units.map j.toMonoidHom b.ζ)) := by
        rw [← e]
        apply Units.ext
        simp [unitS]
        rfl
      rw [e₁, ← map_pow, unitOn, ← map_pow, e₀, map_one, map_one]
    have : c = unitS (s ≫ spMap j) b.ζ ^ Out.stdSymp g i i' := by
      refine root_ext (S := S) hu hcn (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow])
        fun K _ _ x => ?_
      obtain ⟨-, I, hIζ, hI, -⟩ := ob.geom K x _ (hβ K x)
      have h₁ := CommPairing.weilIs_pull hG (ObjDim.isAbelianScheme ob) ob.t.PP.isLB
        (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) hc
      rw [hpt, hpt, hI, hI] at h₁
      have h₂ := I.isom l.A l.A_pos (bas (Pi.single i 1)) (bas (Pi.single i' 1))
      refine (CommutatorPairing.weilIs_unique hG (ObjDim.isAbelianScheme ob) ob.t.PP.isLB h₁ h₂).trans ?_
      rw [hbas, map_zpow, map_unitS (s ≫ spMap j) x ((Spec.preimage (x ≫ s)).hom.comp j)
        (by rw [← Category.assoc, Geo.Tor.spMap_comp, ← hβ K x]), unitOn, unitOn, map_zpow]
      congr 2
      exact Units.ext (hIζ.trans (congrArg _ hζ.symm))
    exact this ▸ hc
  · have e : (toUnit (Out.baseOver S)).left = 𝟙 S :=
      (Category.comp_id _).symm.trans (Over.w (toUnit (Out.baseOver S)))
    show (ob.etaA _).left ≫ 𝟙 _ = (toUnit (Out.baseOver S)).left ≫ (ob.etaA _).left
    rw [e]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have e : (Spec.preimage (x ≫ s)).hom.comp j = β := by
      have : spMap ((Spec.preimage (x ≫ s)).hom.comp j) = spMap β := by
        rw [Geo.Tor.spMap_comp, ← hβ K x, Category.assoc, hx]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
    have e₁ : (Spec.preimage (x ≫ s)).hom bB.ρ = β ρ := by rw [← hρ]; exact RingHom.congr_fun e ρ
    have e₂ : (Spec.preimage (x ≫ s)).hom bB.ζ = β b.ζ := by rw [← hζ]; exact RingHom.congr_fun e b.ζ
    have hx' := ob.geom K x _ (hβ K x)
    rw [e₁, e₂] at hx'
    obtain ⟨hd, I, hIζ, hI, -⟩ := hx'
    refine ⟨hd, I, hIζ, fun i => ?_⟩
    exact (Category.comp_id _).trans ((hI _).symm.trans (hpt _ _ i).symm)
end GlobalTheory.ObjTheta
