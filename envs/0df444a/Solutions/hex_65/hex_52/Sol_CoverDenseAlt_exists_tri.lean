-- Prove2me | solution 1 for CoverDenseAlt.exists_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:27:51.030224+00:00
-- url     : https://prove2.me/submissions/d2f87c81-7b30-4085-84d3-eb7724d3b9e8

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
import Theorems.hex_57.hex_0d.Thm_CoverDenseAlt_le_comp
import Theorems.hex_54.hex_39.Thm_CoverDenseAlt_val_comp
import Theorems.hex_9c.hex_8b.Thm_CoverDenseAlt_val_rep
import Theorems.hex_93.hex_77.Thm_CoverDenseAlt_le_of_nil
import Theorems.hex_c0.hex_03.Thm_CoverDenseAlt_spMap_spMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
variable (J : Ideal A)
namespace CoverDenseAlt
theorem _root_.solution (hJ : J ^ 2 = ⊥) (x o y : Sp A ⟶ Z) {W : Z.Opens} (hW : IsAffineOpen W) (ho : ⊤ ≤ o ⁻¹ᵁ W)
    (hx : spMap (Ideal.Quotient.mk J) ≫ x = spMap (Ideal.Quotient.mk J) ≫ o)
    (hy : spMap (Ideal.Quotient.mk J) ≫ y = spMap (Ideal.Quotient.mk J) ≫ o) :
    ∃ z : Sp (Tri J) ⟶ Z, spMap (p1 J) ≫ z = x ∧ spMap (p2 J) ≫ z = o ∧ spMap (p3 J) ≫ z = y ∧
      (y = o → spMap (mal J hJ) ≫ z = x) ∧ (x = o → spMap (mal J hJ) ≫ z = y) := by
  have hl : ∀ x : Sp A ⟶ Z, spMap (Ideal.Quotient.mk J) ≫ x = spMap (Ideal.Quotient.mk J) ≫ o → ⊤ ≤ x ⁻¹ᵁ W :=
    fun x hx => le_of_nil (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (fun a ha => ⟨2, by
      have := Ideal.Quotient.eq_zero_iff_mem.1 ha
      rw [pow_two, mul_zero_of hJ this this]⟩) (hx ▸ le_comp _ ho)
  have hm : ∀ (x : Sp A ⟶ Z) (hx : spMap (Ideal.Quotient.mk J) ≫ x = spMap (Ideal.Quotient.mk J) ≫ o) s,
      val x W (hl x hx) s - val o W ho s ∈ J := fun x hx s =>
    Ideal.Quotient.eq.1 ((val_comp _ x W (hl x hx) rfl (le_comp _ (hl x hx)) s).symm.trans
      (val_comp _ o W ho hx _ s))
  refine ⟨spMap (triLift J _ _ _ (hm x hx) (hm y hy)) ≫ hW.fromSpec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, spMap_spMap]; exact val_rep x hW _
  · rw [← Category.assoc, spMap_spMap]; exact val_rep o hW _
  · rw [← Category.assoc, spMap_spMap]; exact val_rep y hW _
  · rintro rfl
    rw [← Category.assoc, spMap_spMap]
    refine Eq.trans ?_ (val_rep x hW (hl x hx))
    congr 2
    ext s
    exact sub_add_cancel _ _
  · rintro rfl
    rw [← Category.assoc, spMap_spMap]
    refine Eq.trans ?_ (val_rep y hW (hl y hy))
    congr 2
    ext s
    change val x W _ s - val x W _ s + val y W _ s = _
    rw [sub_self, zero_add]
end CoverDenseAlt
