-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.htp_of_htp_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:26.773966+00:00
-- url     : https://prove2.me/submissions/7b27a295-b515-4411-be78-a19b20e3c7fe

import Mathlib
import Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_a5.hex_c8.Thm_WeilConjectures_TraceFormula_Model_Cx_uniqInv_step

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.htp_of_htp_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

namespace Cx

universe u v v' v''

variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}

variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

/-- Lifts through a quasi-isomorphism from a bounded complex of projectives are unique up to homotopy -/
theorem _root_.solution (hP : ∀ i, N < i → Subsingleton (P.X i)) (hu : IsChain D L u)
    (hq : IsQIso D L u) {a b : ∀ i, P.X i →ₗ[R] D.X i} (ha : IsChain P D a) (hb : IsChain P D b)
    (h : Htp P L (fun i ↦ (u i).comp (a i)) fun i ↦ (u i).comp (b i)) : Htp P D a b := by
  obtain ⟨t, ht⟩ := h
  let c : ∀ i, P.X i →ₗ[R] D.X i := fun i ↦ b i - a i
  have hc' : IsChain P D c := fun i x ↦ by
    simp only [c, LinearMap.sub_apply, map_sub, ha i x, hb i x]
  have hct : ∀ i x, u i (c i x) = hc P L t i x := fun i x ↦ by
    simp only [c, LinearMap.sub_apply, map_sub]
    have := ht i x
    simp only [LinearMap.comp_apply] at this
    rw [this, add_sub_cancel_left]
  have key : ∀ m, m ≤ N + 1 → ∃ s r, UniqInv u c t (N + 1 - m) s r := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨_, _, uniqInv_top hP c t⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, r, hI⟩ := ih (by omega)
      have : N + 1 - m = N - m + 1 := by omega
      rw [this] at hI
      obtain ⟨s', r', hI'⟩ := uniqInv_step hu hq hc' hct (N - m) hI
      exact ⟨s', r', by rwa [show N + 1 - (m + 1) = N - m by omega]⟩
  obtain ⟨s, r, hA, hB, h0⟩ := key (N + 1) le_rfl
  rw [Nat.sub_self] at hA hB h0

  have hzero : ∀ x : P.X 0, c 0 x = s 0 (P.d 0 x) := fun x ↦ by
    have hd : D.d 0 (c 0 x - s 0 (P.d 0 x)) = 0 := by
      rw [map_sub, ← hc' 0 x, hA 0 le_rfl, P.d_d_apply, map_zero, add_zero, sub_self]
    have hu0 : u 0 (c 0 x - s 0 (P.d 0 x)) = 0 := by
      rw [map_sub, hct 0 x, hc_zero_apply, h0 rfl, P.d_d_apply, map_zero, sub_zero, sub_self]
    exact sub_eq_zero.mp (hq.inj0 _ hd hu0)
  refine ⟨s, fun i x ↦ ?_⟩
  have hcx : b i x = a i x + c i x := by simp [c]
  rw [hcx]
  congr 1
  cases i with
  | zero => exact hzero x
  | succ i => exact hA i (Nat.zero_le _) x

end Cx

end WeilConjectures.TraceFormula.Model
end

end
