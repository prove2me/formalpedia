-- Prove2me | solution 1 for GlobalTheory.PushIntegral.mem_range_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:46.412886+00:00
-- url     : https://prove2.me/submissions/d0b4b653-cc74-4ae7-9f1c-5da1960d6559

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PushMemHarmK
import Definitions.hex_66.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColumnMapShift
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_22.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemRangeOfIsIntegral
import Theorems.hex_fb.hex_1b.Thm_GlobalTheory_PushIntegral_mem_range_of_isIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PushIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} (c : Coeff l) {n : ℕ}
namespace GlobalTheory.PushIntegral
theorem _root_.solution (T : CDVR) (io : c.F →+* T.Fr) {k : ℕ} (hk : IsUnit (k : T.V)) (σ : E →+* ℂ) {x : E}
    (hx : (k : E) * x ∈ (1 : Submodule (𝓞 E) E)) : ∃ y : T.V, algebraMap T.V T.Fr y = io (embF c σ x) := by
  obtain ⟨s, hs⟩ := Submodule.mem_one.1 hx
  have hi : IsIntegral ℤ (embF c σ (algebraMap (𝓞 E) E s)) :=
    map_isIntegral_int (embF c σ) (NumberField.RingOfIntegers.isIntegral_coe s)
  obtain ⟨y, hy⟩ := mem_range_of_isIntegral c T io hi
  obtain ⟨u, hu⟩ := hk.exists_left_inv
  refine ⟨u * y, ?_⟩
  have h1 : algebraMap T.V T.Fr u * (k : T.Fr) = 1 := by
    rw [← map_natCast (algebraMap T.V T.Fr), ← map_mul, hu, map_one]
  rw [map_mul, hy, hs, map_mul, map_mul, map_natCast, map_natCast, ← _root_.mul_assoc, h1, _root_.one_mul]
end GlobalTheory.PushIntegral
