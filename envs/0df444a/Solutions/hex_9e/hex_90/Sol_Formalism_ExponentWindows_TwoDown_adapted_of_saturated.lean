-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.adapted_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:45:58.660706+00:00
-- url     : https://prove2.me/submissions/61f8e7ff-df22-49c5-ab4c-fa392ab755c0

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (V : Submodule O (Fin r → O)) (hV : Saturated ϖ V) (b : Module.Basis (Fin r) O (Fin r → O))
    (j : Fin r) (a : O) (ha : ∀ u ∈ V, b.repr u j ∈ Ideal.span {a}) (hab : a • b j ∈ V) :
    b j ∈ V ∨ ∀ u ∈ V, b.repr u j = 0 := by
  by_cases a0 : a = 0
  · right
    intro u hu
    have := ha u hu
    rw [a0, Ideal.mem_span_singleton, zero_dvd_iff] at this
    exact this
  left
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a0 hϖ
  cases n with
  | zero =>
    have h := V.smul_mem (↑w⁻¹ : O) hab
    rw [hw, pow_zero, mul_one, smul_smul, Units.inv_mul, one_smul] at h
    exact h
  | succ m =>
    exfalso
    set a' : O := (w : O) * ϖ ^ m with ha'
    have haa : a = ϖ * a' := by rw [hw, ha', pow_succ]; ring
    have h1 : a' • b j ∈ V := hV _ (by rw [smul_smul, ← haa]; exact hab)
    have h2 := ha _ h1
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Ideal.mem_span_singleton, haa] at h2
    obtain ⟨t, ht⟩ := h2
    have a'0 : a' ≠ 0 := by
      intro h0; apply a0; rw [haa, h0, mul_zero]
    have : a' * 1 = a' * (ϖ * t) := by rw [mul_one]; nth_rewrite 1 [ht]; ring
    have h3 := mul_left_cancel₀ a'0 this
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one t h3.symm)
end Formalism.ExponentWindows.TwoDown
