-- Prove2me | solution 1 for FactorialHypergraph.dim_anchored_of_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:48:54.479147+00:00
-- url     : https://prove2.me/submissions/636c3e72-84f1-4de2-a523-2391a2a537c9

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} {rho : ℕ → ℝ} {C₁ : ℝ}
    (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) (hloc : ∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1)
    (hI : ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁) :
    ∀ w : ℝ, 2 ≤ w →
      ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log w + C₁ := by
  classical
  intro w hw
  have hw0 : (0 : ℝ) < w := by linarith
  set s := P.filter (fun ℓ => ((ℓ : ℕ) : ℝ) ≤ w) with hs
  have hsplit :
      ∑ ℓ ∈ s, rho ℓ * Real.log ℓ / (ℓ : ℝ)
        = (∑ ℓ ∈ s with (2 < ((ℓ : ℕ) : ℝ)), rho ℓ * Real.log ℓ / (ℓ : ℝ))
          + ∑ ℓ ∈ s with ¬ (2 < ((ℓ : ℕ) : ℝ)), rho ℓ * Real.log ℓ / (ℓ : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not s _ _).symm
  -- the part `2 < ℓ ≤ w` is exactly the interval sum with `w₁ = 2`, `w₂ = w`
  have hbig : (s.filter (fun ℓ => 2 < ((ℓ : ℕ) : ℝ)))
      = P.filter (fun ℓ => 2 < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w) := by
    rw [hs, Finset.filter_filter]
    exact Finset.filter_congr (fun ℓ _ => by constructor <;> (intro h; exact ⟨h.2, h.1⟩))
  have h1 : ∑ ℓ ∈ s with (2 < ((ℓ : ℕ) : ℝ)), rho ℓ * Real.log ℓ / (ℓ : ℝ)
      ≤ Real.log (w / 2) + C₁ := by
    rw [hbig]; exact hI 2 w le_rfl hw
  -- the remaining part consists of the single prime `2` (if present) and is `≤ log 2`
  have hsmallsub : (s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ)))) ⊆ {2} := by
    intro ℓ hl
    have hlP : ℓ ∈ P := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1 |>.1
    have hle : ((ℓ : ℕ) : ℝ) ≤ 2 := not_lt.mp (Finset.mem_filter.mp hl).2
    have h2 : (2 : ℕ) ≤ ℓ := (hP ℓ hlP).two_le
    have h2' : (2 : ℝ) ≤ ((ℓ : ℕ) : ℝ) := by exact_mod_cast h2
    have : ((ℓ : ℕ) : ℝ) = 2 := le_antisymm hle h2'
    have : ℓ = 2 := by exact_mod_cast this
    simp [this]
  have hterm : ∀ ℓ ∈ s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ))),
      rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log 2 := by
    intro ℓ hl
    have hlP : ℓ ∈ P := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1 |>.1
    have hle : ((ℓ : ℕ) : ℝ) ≤ 2 := not_lt.mp (Finset.mem_filter.mp hl).2
    have h2 : (2 : ℕ) ≤ ℓ := (hP ℓ hlP).two_le
    have h2' : (2 : ℝ) ≤ ((ℓ : ℕ) : ℝ) := by exact_mod_cast h2
    have heq : ((ℓ : ℕ) : ℝ) = 2 := le_antisymm hle h2'
    have hlogeq : Real.log ℓ = Real.log 2 := by rw [heq]
    have hdiv : rho ℓ / (ℓ : ℝ) ≤ 1 := hloc ℓ hlP
    have hsplit : rho ℓ * Real.log ℓ / (ℓ : ℝ) = (rho ℓ / (ℓ : ℝ)) * Real.log ℓ := by ring
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hsplit, hlogeq]
    nlinarith
  have h2 : ∑ ℓ ∈ s with ¬ (2 < ((ℓ : ℕ) : ℝ)), rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log 2 := by
    have hcard : (s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ)))).card ≤ 1 := by
      have := Finset.card_le_card hsmallsub
      simpa using this
    calc ∑ ℓ ∈ s with ¬ (2 < ((ℓ : ℕ) : ℝ)), rho ℓ * Real.log ℓ / (ℓ : ℝ)
        ≤ ∑ _ℓ ∈ s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ))), Real.log 2 :=
          Finset.sum_le_sum hterm
      _ = (s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ)))).card * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log 2 := by
          have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have : ((s.filter (fun ℓ => ¬ (2 < ((ℓ : ℕ) : ℝ)))).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right this hlog2
      _ = Real.log 2 := one_mul _
  have hlogdiv : Real.log (w / 2) = Real.log w - Real.log 2 :=
    Real.log_div hw0.ne' (by norm_num)
  rw [hsplit]
  linarith [h1, h2, hlogdiv.le, hlogdiv.ge]
end FactorialHypergraph
