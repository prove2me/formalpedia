-- Prove2me | solution 1 for GlobalTheory.LiftPoint.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:24:29.283236+00:00
-- url     : https://prove2.me/submissions/2044f38d-f2f2-4371-8a92-87ed95c609ab

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_30.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubring
import Theorems.hex_b8.hex_f6.Thm_GlobalTheory_LiftPoint_exists_lift_of_valR_mem
import Theorems.hex_51.hex_14.Thm_GlobalTheory_LiftPoint_ext_of_spMap_comp
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_Specialise_HasCoords_mul_unit
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_2d.hex_46.Thm_GlobalTheory_Specialise_exists_lift_of_valR_mem
import Theorems.hex_86.hex_8d.Thm_GlobalTheory_Specialise_ext_of_spMap_comp
import Theorems.hex_e4.hex_92.Thm_GlobalTheory_Specialise_hasCoords_ratio
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LiftPoint
open GlobalTheory.Points GlobalTheory.AmpleSpan GlobalTheory.Specialise
variable {A K : Type} [CommRing A] [CommRing K] {j : A →+* K} {X Y : Scheme.{0}} {f : X ⟶ Y} {H : LB X}
  {I : Type} {t : I → LB.Sec H}
namespace GlobalTheory.LiftPoint
theorem _root_.solution [IsAffine Y] [IsLocalRing A] (ht : EmbedsBy f t) (hj : Function.Injective j) {b : Sp A ⟶ Y}
    {x : Sp K ⟶ X} (hb : x ≫ f = spMap j ≫ b) {c : I → A} (h : HasCoords x t fun l => j (c l)) {m : I}
    (hm : IsUnit (c m)) : ∃ ξ : Sp A ⟶ X, ξ ≫ f = b ∧ spMap j ≫ ξ = x ∧ HasCoords ξ t c := by
  obtain ⟨hD, ρ, hρ, hsurj⟩ := ht.2 m
  have hx := h.le_nonzeroLocus (hm.map j)
  obtain ⟨ξ, hξ, e⟩ := exists_lift_of_valR_mem hj hD x hx fun g => by
    obtain ⟨q, rfl⟩ := hsurj g
    rw [valR_eval₂Hom f x hx]
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, ← valR_eq, hb, valR_spMap_comp j b ⊤ (le_preimage_top _)]
      exact ⟨_, rfl⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X']
      refine mul_mem hp ⟨c l * hm.unit⁻¹.val, (hm.map j).mul_right_cancel ?_⟩
      rw [h.valR_ratio hx (hρ l), ← map_mul, _root_.mul_assoc, IsUnit.val_inv_mul, _root_.mul_one]
  refine ⟨ξ, ext_of_spMap_comp hj ?_, e, ?_⟩
  · rw [← Category.assoc, e, hb]
  · have e' : (fun l => valR ξ (Out.nonzeroLocus (t m)) (ρ l) * c m) = c := funext fun l => hj (by
      rw [map_mul, ← valR_spMap_comp j ξ _ hξ, e]
      exact h.valR_ratio hx (hρ l))
    rw [← e']
    exact (hasCoords_ratio hξ hρ).mul_unit hm
end GlobalTheory.LiftPoint
