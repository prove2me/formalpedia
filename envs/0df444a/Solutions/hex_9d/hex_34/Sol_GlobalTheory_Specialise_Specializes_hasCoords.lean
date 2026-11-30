-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.hasCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:24.153723+00:00
-- url     : https://prove2.me/submissions/16d7d4c5-0bf4-44f3-a97d-ace87b913860

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_Specialise_HasCoords_mul_unit
import Theorems.hex_e4.hex_92.Thm_GlobalTheory_Specialise_hasCoords_ratio
import Theorems.hex_71.hex_2a.Thm_GlobalTheory_Specialise_Specializes_le_preimage
import Theorems.hex_1c.hex_b0.Thm_GlobalTheory_Specialise_Specializes_valR_mul_eq
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top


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
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution (h : Specializes hi ev p b x y) {H : LB X} {ι : Type*} {t : ι → LB.Sec H}
    (hcov : ⨆ l, nonzeroLocus (t l) = ⊤) {r : ι → R} (hx : HasCoords x t fun l => i (r l)) {l₀ : ι}
    (h₀ : ev (r l₀) ≠ 0) : HasCoords y t fun l => ev (r l) := by
  obtain ⟨m, hm⟩ := exists_le_preimage_of_iSup_eq_top y hcov
  choose ρ hρ using fun l => exists_isRatio (t l) (t m)
  have e : ∀ l, valR y _ (ρ l) * ev (r m) = ev (r l) := fun l =>
    h.valR_mul_eq hm (hx.valR_ratio (h.le_preimage hm) (hρ l))
  have hm0 : ev (r m) ≠ 0 := fun h0 => h₀ (by rw [← e l₀, h0, mul_zero])
  simpa only [e] using (hasCoords_ratio hm hρ).mul_unit hm0.isUnit
end Specializes
end GlobalTheory.Specialise
