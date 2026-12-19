-- Prove2me | solution 1 for SelectiveDisclosure.astar_eq_singleton_nhds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:56:29.07278+00:00
-- url     : https://prove2.me/submissions/967d368c-f542-451b-8a6a-b380ec8a52aa

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure
namespace Strict

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem continuous_recvPayoff (E : Environment Θ A) (a : A) :
    Continuous fun π : Θ → ℝ => E.recvPayoff π a := by
  unfold Environment.recvPayoff
  fun_prop

theorem astar_eq_singleton_nhds (E : Environment Θ A) (π : Θ → ℝ) (a : A)
    (h : E.Astar π = {a}) :
    ∃ r > 0, ∀ π' : Θ → ℝ, ‖π' - π‖ ≤ r → E.Astar π' = {a} := by
  classical
  have hstrict : ∀ a', a' ≠ a → E.recvPayoff π a' < E.recvPayoff π a := by
    intro a' ha'
    have ha : a ∈ E.Astar π := by rw [h]; rfl
    rcases (ha a').lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : a' ∈ E.Astar π := fun b => (ha b).trans_eq heq.symm
      rw [h] at this
      exact ha' this
  have hev : ∀ᶠ π' in nhds π, ∀ a', a' ≠ a → E.recvPayoff π' a' < E.recvPayoff π' a := by
    rw [Filter.eventually_all]
    intro a'
    by_cases ha' : a' = a
    · exact Filter.Eventually.of_forall fun _ h' => absurd ha' h'
    · have hc : Continuous fun π' : Θ → ℝ => E.recvPayoff π' a - E.recvPayoff π' a' :=
        (continuous_recvPayoff E a).sub (continuous_recvPayoff E a')
      have h0 : 0 < E.recvPayoff π a - E.recvPayoff π a' := sub_pos.2 (hstrict a' ha')
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0)] with π' hπ' _
      linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun π' hπ' => ?_⟩
  have hd : dist π' π < ε := by rw [dist_eq_norm]; linarith
  have hs := hball hd
  ext a'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ha'
    by_contra hne
    exact absurd (ha' a) (not_le.2 (hs a' hne))
  · rintro rfl b
    by_cases hb : b = a'
    · rw [hb]
    · exact (hs b hb).le

end Strict
end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (π : Θ → ℝ) (a : A) (h : E.Astar π = {a}) :
    ∃ r > 0, ∀ π' : Θ → ℝ, ‖π' - π‖ ≤ r → E.Astar π' = {a} :=
  SelectiveDisclosure.Strict.astar_eq_singleton_nhds E π a h
