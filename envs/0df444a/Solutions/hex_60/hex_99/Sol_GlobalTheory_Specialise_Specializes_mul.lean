-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:21.559122+00:00
-- url     : https://prove2.me/submissions/cd73f242-0ef6-45e8-be4d-ce09bd576aec

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_3c.hex_1a.Thm_GlobalTheory_Specialise_specializes_iff_over
import Theorems.hex_9e.hex_d8.Thm_GlobalTheory_Specialise_Specializes_base_left
import Theorems.hex_72.hex_39.Thm_GlobalTheory_Specialise_Specializes_base_right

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
open MonObj
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {S : Scheme.{0}} {A : Over S}
  {hi : Function.Injective i} {ev : R →+* C} {b : Sp R ⟶ S} {sK : Sp K ⟶ S} {sC : Sp C ⟶ S}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution [MonObj A] {x x' : Over.mk sK ⟶ A} {y y' : Over.mk sC ⟶ A}
    (h : Specializes hi ev A.hom b x.left y.left) (h' : Specializes hi ev A.hom b x'.left y'.left) :
    Specializes hi ev A.hom b (x * x').left (y * y').left := by
  have hK := h.base_left
  have hC := h.base_right
  obtain ⟨ξ, rfl, rfl⟩ := (specializes_iff_over hK hC x y).1 h
  obtain ⟨ξ', rfl, rfl⟩ := (specializes_iff_over hK hC x' y').1 h'
  exact (specializes_iff_over hK hC _ _).2 ⟨ξ * ξ', MonObj.comp_mul _ _ _, MonObj.comp_mul _ _ _⟩
end Specializes
end GlobalTheory.Specialise
