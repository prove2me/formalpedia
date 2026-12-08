-- Prove2me | solution 1 for HKA.finite_dimensional_is_pi
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:23:57.320322+00:00
-- url     : https://prove2.me/submissions/0170d0ff-79be-495d-9441-323d80b88c35

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities

open HKA

/-! Solution to `HKA.finite_dimensional_is_pi`. Evaluating the standard polynomial `S_m` at
`f` gives `Σ_σ sgn(σ) f(σ 0) ⋯ f(σ (m-1))`, which is the alternatization of the multilinear
map `(a_0, …, a_{m-1}) ↦ a_0 ⋯ a_{m-1}` applied to `i ↦ f i`. An alternating map vanishes on
linearly dependent families, and `m = 2d` vectors in a `d`-dimensional space are dependent
when `d ≥ 1`. If `d = 0` the algebra is the zero ring. No reused code. -/

lemma hka_eval_standardPoly (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (m : ℕ)
    (f : ℕ → A) :
    FreeAlgebra.lift K f (standardPoly K m) =
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin K m A)
        (fun i : Fin m => f i) := by
  rw [MultilinearMap.alternatization_apply, standardPoly, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, map_list_prod, List.map_map, MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map, Units.smul_def,
    ← Int.cast_smul_eq_zsmul K]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]

theorem solution (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsPolynomialIdentity K A (standardPoly K (2 * Module.finrank K A)) := by
  intro f
  rw [hka_eval_standardPoly]
  rcases Nat.eq_zero_or_pos (Module.finrank K A) with hd | hd
  · have : Subsingleton A := Module.finrank_zero_iff.1 hd
    exact Subsingleton.elim _ _
  · apply AlternatingMap.map_linearDependent
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
