-- Prove2me | solution 1 for GlobalTheory.ZH.not_isUnit_OO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:04:35.564252+00:00
-- url     : https://prove2.me/submissions/c9ad17a0-6f34-45ec-90e2-629d745091e4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
namespace GlobalTheory.ZH
theorem _root_.solution {p : ℕ} [Fact p.Prime] (x : OO p) : ¬ IsUnit x ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have hx : ‖(x : PadicAlgCl p)‖ ≤ 1 := (mem_OO_iff _).1 x.2
  constructor
  · intro h
    by_contra h'
    have h1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm hx (not_lt.1 h')
    have h0 : (x : PadicAlgCl p) ≠ 0 := by
      intro e
      rw [e, norm_zero] at h1
      exact zero_ne_one h1
    apply h
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : PadicAlgCl p)⁻¹, (mem_OO_iff _).2 (by rw [norm_inv, h1, inv_one])⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ h0)
  · rintro h ⟨u, rfl⟩
    have h2 : ‖(((u⁻¹ : (OO p)ˣ) : OO p) : PadicAlgCl p)‖ ≤ 1 := (mem_OO_iff _).1 ((u⁻¹ : (OO p)ˣ) : OO p).2
    have e : ((u : OO p) : PadicAlgCl p) * (((u⁻¹ : (OO p)ˣ) : OO p) : PadicAlgCl p) = 1 := by
      have := congrArg (fun y : OO p => (y : PadicAlgCl p)) u.mul_inv
      simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using this
    have e2 : ‖((u : OO p) : PadicAlgCl p)‖ * ‖(((u⁻¹ : (OO p)ˣ) : OO p) : PadicAlgCl p)‖ = 1 := by
      rw [← norm_mul, e, norm_one]
    have e3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((u : OO p) : PadicAlgCl p))
    linarith
end GlobalTheory.ZH
