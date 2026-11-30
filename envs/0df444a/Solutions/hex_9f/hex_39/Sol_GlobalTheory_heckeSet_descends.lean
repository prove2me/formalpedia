-- Prove2me | solution 1 for GlobalTheory.heckeSet_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:40.494679+00:00
-- url     : https://prove2.me/submissions/d6fc0ee6-ca1d-4693-9724-c8d3e02df3cc

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_HkSetDesc_exists_lift
import Theorems.hex_81.hex_1c.Thm_GlobalTheory_HkSetDesc_torsion_onto
import Theorems.hex_ab.hex_08.Thm_GlobalTheory_HkSetDesc_heckeKer_comap
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_87.hex_c2.Thm_GlobalTheory_HkSetPull_exists_equiv
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_HkSetPull_heckeKer_iff
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory.HkSetDesc
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (𝔓 : Ideal (𝓞 E)) (p i : ℕ) (S S' : Scheme.{0}) (s : S ⟶ Sp (KA l)) (s' : S' ⟶ Sp (KA l)) (f : S' ⟶ S) (o : Ob D l s) (o' : Ob D l s') (m : ObjMap o' o f) (K : Set o.t.G.left), admitted l 𝔓 p → Surjective f → HeckeSet D o'.t 𝔓 p i (m.toSABMap.φ ⁻¹' K) → HeckeSet D o.t 𝔓 p i K := by
  intro E _ _ _ H D l 𝔓 p i S S' s s' f o o' m K hA hf hK k _ _ x
  obtain ⟨k', _, _, β, x', hx'⟩ := exists_lift f x
  have hxs : x ≫ s = spMap (Spec.preimage (x ≫ s)).hom := (Spec.map_preimage (x ≫ s)).symm
  obtain ⟨-, I, -⟩ := o.geom k x _ hxs
  have hxs' : (x' ≫ f) ≫ s = spMap (Spec.preimage ((x' ≫ f) ≫ s)).hom := (Spec.map_preimage _).symm
  obtain ⟨-, I', -⟩ := o.geom k' (x' ≫ f) _ hxs'
  have hn : 0 < p ^ 2 := pow_pos hA.2.2.1.pos 2
  let e : Over.mk (x' ≫ f) ⟶ Over.mk x := Over.homMk (spMap β) hx'.symm
  have hepi : Epi (spMap β) := Flat.epi_of_flat_of_surjective (spMap β)
  let r : (Over.mk x ⟶ o.t.G) →* (Over.mk (x' ≫ f) ⟶ o.t.G) :=
    { toFun := fun z => e ≫ z
      map_one' := comp_one e
      map_mul' := fun a b => comp_mul e a b }
  have hr : Function.Injective r := by
    intro a b hab
    apply Over.OverMorphism.ext
    apply (cancel_epi (spMap β)).1
    exact congrArg (fun z => CommaMorphism.left z) hab
  have hs : ∀ y : Over.mk (x' ≫ f) ⟶ o.t.G, y ^ (p ^ 2) = 1 → ∃ z, r z = y :=
    fun y hy => torsion_onto I I' r hr hn y hy
  have hAb : IsAbelianScheme o.t.G := by
    constructor
    all_goals first
      | exact inferInstance
      | exact o.proper
      | exact o.t.comm
      | exact o.t.semi.smooth
      | exact o.t.semi.geomConnected
  have hinj : Function.Injective (Units.map e.left.appTop.hom.toMonoidHom) := by
    apply Units.map_injective
    show Function.Injective (Spec.map (CommRingCat.ofHom β)).appTop.hom
    intro a b hab
    have key := congrArg (fun g => g.hom) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom β))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at key
    have h1 := RingHom.congr_fun key a
    have h2 := RingHom.congr_fun key b
    simp only [RingHom.comp_apply] at h1 h2
    rw [hab, h2] at h1
    have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (β.injective h1)
    simpa using h3.symm
  have hw : ∀ (a b : Over.mk x ⟶ o.t.G), a ^ (p ^ 2) = 1 → b ^ (p ^ 2) = 1 →
      Out.WeilIs o.t.G o.t.PP.L ((p : ℤ) ^ 2) (r a) (r b) 1 →
      Out.WeilIs o.t.G o.t.PP.L ((p : ℤ) ^ 2) a b 1 := by
    intro a b ha hb hab
    obtain ⟨u, rfl⟩ := (I.onto _ hn a).1 ha
    obtain ⟨v, rfl⟩ := (I.onto _ hn b).1 hb
    have h1 := I.isom _ hn u v
    have hpp : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; rfl
    simp only [hpp] at h1
    have h2 := GlobalTheory.CommPairing.weilIs_pull GlobalTheory.globalFns_holds hAb o.t.PP.isLB e h1
    have h3 := GlobalTheory.CommutatorPairing.weilIs_unique GlobalTheory.globalFns_holds hAb o.t.PP.isLB h2 hab
    rw [hinj (h3.trans (map_one _).symm)] at h1
    exact h1
  obtain ⟨C', hC'K, hC'⟩ := hK k' x'
  obtain ⟨ρ, hρ⟩ := GlobalTheory.HkSetPull.exists_equiv m.toSABMap.cart (Over.mk x')
  let C2 : Subgroup (Over.mk (x' ≫ f) ⟶ o.t.G) := C'.map ρ.toMonoidHom
  have hC2 : o.t.HeckeKer (Over.mk (x' ≫ f)) D 𝔓 p i C2 := by
    refine (GlobalTheory.HkSetPull.heckeKer_iff D 𝔓 p i m.toSABMap (Over.mk x') C' C2 ?_).1 hC'
    intro u v huv
    have hv : v = ρ u := Over.OverMorphism.ext (by rw [hρ]; exact huv)
    rw [hv, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  refine ⟨C2.comap r, ?_, heckeKer_comap D 𝔓 p i o.t e r (fun _ => rfl) hA.2.2.2.1 hr hs hw C2 hC2⟩
  intro z
  rw [Subgroup.mem_comap, Subgroup.mem_map_equiv, hC'K]
  have hu := hρ (ρ.symm (r z))
  rw [MulEquiv.apply_symm_apply] at hu
  simp only [Set.range_subset_iff, Set.mem_preimage]
  constructor
  · intro h w
    obtain ⟨y, rfl⟩ := Surjective.surj (f := spMap β) w
    have := h y
    rw [← Scheme.Hom.comp_apply, ← hu] at this
    exact this
  · intro h y
    rw [← Scheme.Hom.comp_apply, ← hu]
    exact h _
end GlobalTheory
