-- Prove2me | solution 1 for GlobalTheory.HkSetDesc.heckeKer_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:10.051905+00:00
-- url     : https://prove2.me/submissions/eeda495f-4baf-49c8-ab78-bd9e855d7943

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
import Theorems.hex_22.hex_d5.Thm_GlobalTheory_HkSetDesc_comp_act_natCast
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_HkSetDesc_card_preimage
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
open GlobalTheory GlobalTheory.HkSetDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {S : Scheme.{0}}
namespace GlobalTheory.HkSetDesc
theorem _root_.solution (D : Datum H) (P : Ideal (𝓞 E)) (p i : ℕ) (t : SAB H S) {T T' : Over S} (e : T' ⟶ T)
    (r : (T ⟶ t.G) →* (T' ⟶ t.G)) (he : ∀ x, r x = e ≫ x) (hp : (p : 𝓞 E) ∈ P)
    (hr : Function.Injective r) (hs : ∀ y, y ^ (p ^ 2) = 1 → ∃ x, r x = y)
    (hw : ∀ x y, x ^ (p ^ 2) = 1 → y ^ (p ^ 2) = 1 → Out.WeilIs t.G t.PP.L ((p : ℤ) ^ 2) (r x) (r y) 1 →
      Out.WeilIs t.G t.PP.L ((p : ℤ) ^ 2) x y 1)
    (C : Subgroup (T' ⟶ t.G)) (hC : t.HeckeKer T' D P p i C) : t.HeckeKer T D P p i (C.comap r) := by
  have hcomm : ∀ (x : T ⟶ t.G) (a : 𝓞 E), r (x ≫ t.act.act a) = r x ≫ t.act.act a := by
    intro x a
    rw [he, he, Category.assoc]
  have htors : ∀ (J : Ideal (𝓞 E)) (x : T ⟶ t.G), x ∈ t.tors T J ↔ r x ∈ t.tors T' J := by
    intro J x
    simp only [SAB.tors, Set.mem_ofPred_eq]
    refine forall₂_congr fun a _ => ?_
    rw [← hcomm]
    constructor
    · intro h
      rw [h, map_one]
    · intro h
      apply hr
      rw [h, map_one]
  have hkill : ∀ (z : T' ⟶ t.G) (J : Ideal (𝓞 E)), (p : 𝓞 E) ^ 2 ∈ J → z ∈ t.tors T' J → z ^ (p ^ 2) = 1 := by
    intro z J hJ hz
    rw [← comp_act_natCast t z (p ^ 2), Nat.cast_pow]
    exact hz _ hJ
  have hsp : (p : 𝓞 E) ^ 2 ∈ Ideal.span {(p : 𝓞 E)} :=
    Ideal.mem_span_singleton.mpr (dvd_pow_self _ two_ne_zero)
  have hmem : (p : 𝓞 E) ^ 2 ∈ Ideal.span {(p : 𝓞 E)} * P.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [sq]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
    simpa using Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) hp
  have hpow : ∀ x : T ⟶ t.G, r x ^ (p ^ 2) = 1 → x ^ (p ^ 2) = 1 := by
    intro x h
    apply hr
    rw [map_pow, h, map_one]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a
    rw [Subgroup.mem_comap, hcomm]
    exact c1 _ hx a
  · intro J hJ x hx
    exact c2 J hJ ((htors J x).1 hx)
  · intro x hx
    exact (htors _ x).2 (c3 hx)
  · intro x hx y hy
    exact hw x y (hpow x (hkill _ _ hmem (c3 hx))) (hpow y (hkill _ _ hmem (c3 hy))) (c4 _ hx _ hy)
  · rw [← c5]
    exact card_preimage r hr (C : Set (T' ⟶ t.G)) (fun y hy => hs y (hkill y _ hmem (c3 hy)))
  · have e1 : t.tors T (Ideal.span {(p : 𝓞 E)}) = r ⁻¹' t.tors T' (Ideal.span {(p : 𝓞 E)}) :=
      Set.ext fun x => htors _ x
    have e2 : (C.comap r : Set (T ⟶ t.G)) ∩ t.tors T (Ideal.span {(p : 𝓞 E)}) =
        r ⁻¹' ((C : Set (T' ⟶ t.G)) ∩ t.tors T' (Ideal.span {(p : 𝓞 E)})) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_comap]
      rw [htors]
    rw [e2, e1, card_preimage r hr _ (fun y hy => hs y (hkill y _ hsp hy)),
      card_preimage r hr _ (fun y hy => hs y (hkill y _ hsp hy.2))]
    exact c6
end GlobalTheory.HkSetDesc
