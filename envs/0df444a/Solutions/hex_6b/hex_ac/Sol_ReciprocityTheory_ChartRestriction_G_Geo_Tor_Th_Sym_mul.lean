-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.Sym.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:56.270395+00:00
-- url     : https://prove2.me/submissions/93aeb9e8-05a2-4dcb-b7a2-358464ccd797

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {ν ν' : A → U} {N : ℕ} {g h : Th A U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Th.Sym
theorem _root_.solution (s : g.Sym ν N) (t : h.Sym ν N) (c : Commute g h) : (g * h).Sym ν N := by
  refine ⟨by rw [c.mul_pow, s.pow, t.pow, _root_.mul_one], fun y => ?_⟩
  have a₁ := congrArg Additive.ofMul (s.sym y)
  have a₂ := congrArg Additive.ofMul (t.sym (y * g.x⁻¹))
  have a₃ := congrArg (fun q : Th A U => Additive.ofMul (q.f (y * g.x⁻¹ * h.x⁻¹))) c.eq
  have e₁ : y * (g.x * h.x)⁻¹ = y * g.x⁻¹ * h.x⁻¹ := by rw [mul_inv, _root_.mul_assoc]
  have e₂ : (y * g.x⁻¹)⁻¹ = y⁻¹ * g.x := by rw [mul_inv, inv_inv]
  apply Additive.ofMul.injective
  simp only [Th.mul_f, Th.adapted_frame_mul_vecMulVec, e₁, e₂, inv_mul_cancel_right, ofMul_mul] at a₁ a₂ a₃ ⊢
  linear_combination (norm := abel) a₁ + a₂ + a₃
end Th.Sym
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
