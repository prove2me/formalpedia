-- Prove2me | solution 1 for Erdos266.shifted_sum_rational
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:20:13.127134+00:00
-- url     : https://prove2.me/submissions/75961988-b04e-4d3c-8dcf-b372c38f6842

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_4a.hex_9e.Def_Erdos266_Glue
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
public import Theorems.hex_84.hex_06.Thm_Erdos266_bad_finite
public import Theorems.hex_73.hex_63.Thm_Erdos266_f_cast
public import Theorems.hex_0d.hex_f1.Thm_Erdos266_f_eq_sum
public import Theorems.hex_6b.hex_ff.Thm_Erdos266_m_ne_zero


set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
variable {a : ℕ → ℕ}
namespace Erdos266
theorem _root_.solution (ha : StrictMono a)
    (hf : ∀ i, 1 ≤ i → ∃ q : ℚ, HasSum (fun n => f i (a n)) (q : ℝ)) :
    ∀ j : ℕ, ∃ q : ℚ, HasSum (fun n => ((a n : ℝ) + (tSeq j : ℝ))⁻¹) (q : ℝ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  classical
  choose! Q hQ using IH
  obtain ⟨x, hx⟩ := hf (j + 1) (Nat.le_add_left 1 j)
  -- the linear combination of the already-known shifted sums
  have hlin : HasSum
      (fun n => ∑ k ∈ range j, (m (j + 1) k : ℝ) * ((a n : ℝ) + (tSeq k : ℝ))⁻¹)
      (∑ k ∈ range j, (m (j + 1) k : ℝ) * (Q k : ℝ)) :=
    hasSum_sum fun k hk => (hQ k (mem_range.mp hk)).mul_left _
  -- the remainder series, which off the poles is the diagonal term
  set h : ℕ → ℝ := fun n => f (j + 1) (a n)
      - ∑ k ∈ range j, (m (j + 1) k : ℝ) * ((a n : ℝ) + (tSeq k : ℝ))⁻¹ with hh
  set F : ℕ → ℝ := fun n => (m (j + 1) j : ℝ) * ((a n : ℝ) + (tSeq j : ℝ))⁻¹
    with hF
  have hhsum : HasSum h ((x : ℝ) - ∑ k ∈ range j, (m (j + 1) k : ℝ) * (Q k : ℝ)) :=
    hx.sub hlin
  -- off the finite bad set, `h = F`
  set B : Finset ℕ := (bad_finite ha (j + 1)).toFinset with hB
  have hgood : ∀ n ∉ B, h n = F n := by
    intro n hn
    have hnb : ∀ k ∈ range (j + 1), (a n : ℚ) + tSeq k ≠ 0 := by
      intro k hk hzero
      exact hn (by rw [hB, Set.Finite.mem_toFinset]; exact ⟨k, hk, hzero⟩)
    have hnb' : ∀ k ∈ range (j + 1), ((a n : ℕ) : ℝ) + (tSeq k : ℝ) ≠ 0 := by
      intro k hk
      have hcast : ((a n : ℕ) : ℝ) + (tSeq k : ℝ) = (((a n : ℚ) + tSeq k : ℚ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hnb k hk
    have hdecomp := f_eq_sum (i := j + 1) (Nat.le_add_left 1 j) hnb'
    simp only [hh, hF]
    rw [hdecomp, sum_range_succ]
    ring
  -- hence the correction series has finite support and a rational sum
  have hcorr : HasSum (fun n => h n - F n) (∑ n ∈ B, (h n - F n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [hgood n hn, sub_self]
  have hFsum : HasSum F ((x : ℝ) - ∑ k ∈ range j, (m (j + 1) k : ℝ) * (Q k : ℝ)
      - ∑ n ∈ B, (h n - F n)) := by
    have := hhsum.sub hcorr
    simpa using this
  -- the correction is a cast of an explicit rational
  set rc : ℕ → ℚ := fun n =>
    (∏ k ∈ range (j + 1), ((a n : ℚ) + tSeq k))⁻¹
      - ∑ k ∈ range j, m (j + 1) k * ((a n : ℚ) + tSeq k)⁻¹
      - m (j + 1) j * ((a n : ℚ) + tSeq j)⁻¹ with hrc
  have hcast : ∀ n, h n - F n = ((rc n : ℚ) : ℝ) := by
    intro n
    simp only [hh, hF, hrc]
    rw [f_cast]
    push_cast
    ring
  -- solve for the diagonal term
  have hm : ((m (j + 1) j : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast m_ne_zero (j + 1) j
  refine ⟨(m (j + 1) j)⁻¹ * (x - ∑ k ∈ range j, m (j + 1) k * Q k - ∑ n ∈ B, rc n), ?_⟩
  have hdiag := hFsum.mul_left ((m (j + 1) j : ℝ))⁻¹
  have hfun : (fun n => ((m (j + 1) j : ℝ))⁻¹ * F n)
      = fun n => ((a n : ℝ) + (tSeq j : ℝ))⁻¹ := by
    funext n
    simp only [hF]
    rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  rw [hfun] at hdiag
  have hval : ((m (j + 1) j : ℝ))⁻¹ * ((x : ℝ)
        - ∑ k ∈ range j, (m (j + 1) k : ℝ) * (Q k : ℝ) - ∑ n ∈ B, (h n - F n))
      = (((m (j + 1) j)⁻¹
          * (x - ∑ k ∈ range j, m (j + 1) k * Q k - ∑ n ∈ B, rc n) : ℚ) : ℝ) := by
    rw [sum_congr rfl fun n _ => hcast n]
    push_cast
    ring
  rw [hval] at hdiag
  exact hdiag
end Erdos266
