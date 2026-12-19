-- Prove2me | solution 1 for PrimeGaps.main_bounds
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:19.248074+00:00
-- url     : https://prove2.me/submissions/474e5b7c-4402-4d54-8236-3f39cd7b2b5b

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_b2.hex_18.Thm_PrimeGaps_density_transfer
import Theorems.hex_6f.hex_e5.Thm_PrimeGaps_meets_of_DHL

set_option autoImplicit false
section
/-! Extracting 50 admissible offsets from arbitrary integer sets.
The continuation in each step handles every subset of the new size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {m n p q : ℕ} {ps : List ℕ}



































private theorem Threshold.pos {r : ℕ} (h : Threshold q r) : 0 < q ∧ 1 < r := by
  unfold Threshold at h
  omega





end PrimeGaps
end

section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}





















private theorem prime_gap_bounds (hL : DHL 50) {q r : ℕ} (ht : Threshold q r) :
    DeltaStar r (scaled PreGap q) ∧
    (∀ N, N / (r-1) ≤ (window (scaled PreGap q) 0 N).card) ∧
    UniformBound (scaled PreGap q) (r-1) :=
  density_transfer (meets_of_DHL hL) ht

end PrimeGaps
end

section
/-! The density results as real limit inferiors. -/
namespace PrimeGaps
open Finset Filter Topology
noncomputable section











private theorem lower_estimate {f : ℕ → ℝ} {a D B : ℝ}
    (hu : ∀ n : ℕ, 1 ≤ n → f n ≤ B)
    (hl : ∀ n : ℕ, 1 ≤ n → a - D / (n:ℝ) ≤ f n) :
    a ≤ liminf f atTop := by
  have up : ∀ᶠ n in atTop, f n ≤ B := eventually_atTop.mpr ⟨1,hu⟩
  have hlim : Tendsto (fun n : ℕ => a - D / (n:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub
      ((tendsto_const_nhds (x:=D)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le up).isCoboundedUnder_ge
  filter_upwards [hlim.eventually (lt_mem_nhds hb),eventually_ge_atTop 1] with n hn hn1
  exact le_trans (le_of_lt hn) (hl n hn1)

private theorem UniformBound.lower {E : ℕ → Prop} {k : ℕ} (h : UniformBound E k) (hk : 0 < k) :
    (1:ℝ) / k ≤ lowerBanach E := by
  classical
  obtain ⟨D,hD⟩ := h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold lowerBanach
  apply lower_estimate (B:=1) (D:=(D:ℝ))
  · intro n hn
    have bd : BddBelow (Set.range (windowRatio E n)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨b,rfl⟩
      unfold windowRatio
      positivity
    apply (ciInf_le bd 0).trans
    unfold windowRatio
    have hh : (window E 0 n).card ≤ n := by
      have h := card_le_card (show window E 0 n ⊆ Ioc 0 (0+n) from filter_subset _ _)
      simpa using h
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    rw [one_mul]
    exact_mod_cast hh
  · intro n hn
    apply le_ciInf
    intro b
    have hi : (n:ℝ) ≤ (k:ℝ) * ((window E b n).card:ℝ) + (D:ℝ) := by
      exact_mod_cast hD b n
    unfold windowRatio
    have hn' : 0 < (n:ℝ) := by positivity
    have hp : 0 < (k:ℝ) := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) D)]










end
end PrimeGaps
end

section
/-! Public entry point. All cited results from analytic number theory enter
as explicit hypotheses in theorem statements. -/
namespace PrimeGaps

/-- All three conclusions for the main difference set theorem. -/
theorem main_bounds (sieve : DHL 50) {q r : ℕ} (ht : Threshold q r) :
    DeltaStar r (scaled PreGap q) ∧
    (∀ N, N / (r-1) ≤ (window (scaled PreGap q) 0 N).card) ∧
    (1:ℝ) / ((r-1:ℕ):ℝ) ≤ lowerBanach (scaled PreGap q) := by
  obtain ⟨hit,count,unif⟩ := prime_gap_bounds sieve ht
  exact ⟨hit,count,unif.lower (by have := ht.pos; omega)⟩





end PrimeGaps

namespace PrimeGaps





end PrimeGaps
end

theorem solution : PrimeGaps.DHL 50 →
  ∀ {q r : ℕ},
    PrimeGaps.Threshold q r →
      PrimeGaps.DeltaStar r (PrimeGaps.scaled PrimeGaps.PreGap q) ∧
        (∀ (N : ℕ), N / (r - 1) ≤ (PrimeGaps.window (PrimeGaps.scaled PrimeGaps.PreGap q) 0 N).card) ∧
          1 / ↑(r - 1) ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap q) := @PrimeGaps.main_bounds
