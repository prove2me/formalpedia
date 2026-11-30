-- Prove2me | solution 1 for GlobalTheory.Dict.Patch.exists_nat_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:36:25.513641+00:00
-- url     : https://prove2.me/submissions/74aa765f-b831-4f29-9913-155e7be89b7b

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Patch
open GlobalTheory.SW.Base
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Dict.Patch
theorem _root_.solution (𝔞 : Ideal (𝓞 E)) (M : ℕ) (h0 : 𝔞 ≠ ⊥)
    (h : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)})) : ∃ a : ℕ, 0 < a ∧ a.Coprime M ∧ (a : 𝓞 E) ∈ 𝔞 := by
  have ex : ∃ a : ℕ, 0 < a ∧ (a : 𝓞 E) ∈ 𝔞 :=
    ⟨Ideal.absNorm 𝔞, Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), Ideal.absNorm_mem 𝔞⟩
  obtain ⟨ha0, ha⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, ha0, ?_, ha⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.1 h
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left (Nat.find ex) M
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right (Nat.find ex) M
  set g := Nat.gcd (Nat.find ex) M with hg
  have hpos : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hmem : (a' : 𝓞 E) ∈ 𝔞 := by
    have e : (a' : 𝓞 E) = a' * x + (z * m') * (Nat.find ex : ℕ) := by
      have e1 : (M : 𝓞 E) = g * m' := by exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 E) hm'
      have e2 : ((Nat.find ex : ℕ) : 𝓞 E) = g * a' := by exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 E) ha'
      rw [e2]
      rw [e1] at hxy
      linear_combination (-(a' : 𝓞 E)) * hxy
    rw [e]
    exact 𝔞.add_mem (𝔞.mul_mem_left _ hx) (𝔞.mul_mem_left _ ha)
  have hle : Nat.find ex ≤ a' := Nat.find_min' ex ⟨hpos, hmem⟩
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h] at ha'; omega)
  have : g ≤ 1 := by
    by_contra hc
    have : 2 * a' ≤ g * a' := Nat.mul_le_mul_right _ (by omega)
    omega
  show g = 1
  omega
end GlobalTheory.Dict.Patch
