-- Prove2me | solution 1 for pi_normality_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:19:35.528254+00:00
-- url     : https://prove2.me/submissions/2ad42775-9a8c-4e00-80ee-e16621fdc17c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c5.hex_43.Thm_PiNormality_geometric_orbit_equidistributed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

set_option autoImplicit false
open Filter Topology

namespace PiNormalityResearch


theorem digit_window (x : ℝ) (hx : 0 ≤ x) (b : ℕ) (hb : 0 < b) (d : ℕ) :
    Nat.floor (x * (b : ℝ)) % b = d ↔
      Int.fract x ∈ Set.Ico ((d : ℝ) / b) (((d : ℝ) + 1) / b) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnonneg : 0 ≤ Int.fract x * (b : ℝ) :=
    mul_nonneg (Int.fract_nonneg x) hbR.le
  have hf : Nat.floor (Int.fract x * (b : ℝ)) = Nat.floor (x * (b : ℝ)) % b := by
    apply (Nat.floor_eq_iff hnonneg).2
    have hdiv : Nat.floor (x * (b : ℝ)) / b = Nat.floor x :=
      Nat.mul_cast_floor_div_cancel (Nat.ne_of_gt hb) x
    have heqN := Nat.mod_add_div (Nat.floor (x * (b : ℝ))) b
    rw [hdiv] at heqN
    have heqR : ((Nat.floor (x * (b : ℝ)) % b : ℕ) : ℝ) +
        (b : ℝ) * (Nat.floor x : ℝ) = (Nat.floor (x * (b : ℝ)) : ℝ) := by
      exact_mod_cast heqN
    have hlo := Nat.floor_le (mul_nonneg hx hbR.le)
    have hhi := Nat.lt_floor_add_one (x * (b : ℝ))
    have hfract : (Nat.floor x : ℝ) + Int.fract x = x := by
      rw [natCast_floor_eq_intCast_floor hx]
      exact Int.floor_add_fract x
    constructor <;> nlinarith
  rw [← hf, Nat.floor_eq_iff hnonneg]
  exact and_congr (div_le_iff₀ hbR).symm (lt_div_iff₀ hbR).symm


theorem simple_of_geometric_orbit (x : ℝ) (hx : 0 ≤ x) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d < b)
    (hOrbit : ∀ (a c : ℝ), 0 ≤ a → a ≤ c → c ≤ 1 →
      Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun k =>
          Int.fract (x * (b : ℝ) ^ k) ∈ Set.Ico a c)).card : ℝ) / (n : ℝ))
        atTop (nhds (c - a))) :
    Filter.Tendsto (fun n : ℕ =>
      ((Finset.range n).filter (fun k =>
        Nat.floor (x * (b : ℝ) ^ k) % b = d)).card / (n : ℝ))
    Filter.atTop (nhds (1 / b)) := by
  let s : ℕ → ℕ := fun k => Nat.floor (x * (b : ℝ) ^ k) % b
  let t : ℕ → ℕ := fun i => s (i + 1)
  let A : ℕ → ℕ := fun n => ((Finset.range n).filter (fun k => s k = d)).card
  let B : ℕ → ℕ := fun n => ((Finset.range n).filter (fun i => t i = d)).card
  have hdigit (i : ℕ) : t i = s (i + 1) := rfl
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hBtend : Tendsto (fun n : ℕ => (B n : ℝ) / (n : ℝ)) atTop
      (nhds (1 / (b : ℝ))) := by
    have ha : (0 : ℝ) ≤ (d : ℝ) / b := div_nonneg (Nat.cast_nonneg d) hbR.le
    have hac : (d : ℝ) / b ≤ ((d : ℝ) + 1) / b := by
      apply div_le_div_of_nonneg_right _ hbR.le
      linarith
    have hc : ((d : ℝ) + 1) / b ≤ 1 := by
      apply (div_le_iff₀ hbR).2
      have : (d : ℝ) + 1 ≤ b := by exact_mod_cast (by omega : d + 1 ≤ b)
      simpa using this
    have h := hOrbit ((d : ℝ) / b) (((d : ℝ) + 1) / b) ha hac hc
    have hw : ((d : ℝ) + 1) / b - (d : ℝ) / b = 1 / (b : ℝ) := by ring
    rw [hw] at h
    have hcounts (n : ℕ) : B n =
        ((Finset.range n).filter (fun k => Int.fract (x * (b : ℝ) ^ k) ∈
          Set.Ico ((d : ℝ) / b) (((d : ℝ) + 1) / b))).card := by
      dsimp [B, t, s]
      congr 1
      apply Finset.filter_congr
      intro k _
      rw [pow_succ, ← mul_assoc]
      exact digit_window (x * (b : ℝ) ^ k)
        (mul_nonneg hx (pow_nonneg (Nat.cast_nonneg b) k)) b (by omega) d
    simpa only [hcounts] using h

  -- Finite combinatorics: A n and B n differ by at most one.
  have hS_sub (n : ℕ) :
      ((Finset.range n).filter (fun k => s k = d)).card ≤
        ((Finset.range (n + 1)).filter (fun k => s k = d)).card := by
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ n)))

  have hB_le_S (n : ℕ) : B n ≤
      ((Finset.range (n + 1)).filter (fun k => s k = d)).card := by
    let e : ℕ ↪ ℕ := ⟨Nat.succ, by intro a c h; exact Nat.succ.inj h⟩
    dsimp [B]
    rw [← Finset.card_map e]
    apply Finset.card_le_card
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨i, hi, hik⟩
    subst k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · have hi' := (Finset.mem_filter.mp hi).1
      simp only [Finset.mem_range] at hi'
      change i + 1 < n + 1
      omega
    · change s (i + 1) = d
      rw [← hdigit i]
      exact (Finset.mem_filter.mp hi).2

  have hS_le_B1 (n : ℕ) :
      ((Finset.range (n + 1)).filter (fun k => s k = d)).card ≤ B n + 1 := by
    let e : ℕ ↪ ℕ := ⟨Nat.succ, by intro a c h; exact Nat.succ.inj h⟩
    let T := (Finset.range n).filter (fun i => t i = d)
    calc
      ((Finset.range (n + 1)).filter (fun k => s k = d)).card
          ≤ (insert 0 (T.map e)).card := by
              apply Finset.card_le_card
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_range] at hk
              by_cases h0 : k = 0
              · simp [h0]
              · have hkpos : 0 < k := Nat.pos_of_ne_zero h0
                have hkim : k ∈ T.map e := by
                  refine Finset.mem_map.mpr ⟨k - 1, ?_, ?_⟩
                  · dsimp [T]
                    simp only [Finset.mem_filter, Finset.mem_range]
                    constructor
                    · omega
                    · have hkm1 : k - 1 + 1 = k := by omega
                      rw [hdigit (k - 1), hkm1]
                      exact hk.2
                  · change k - 1 + 1 = k
                    omega
                simp [hkim]
      _ ≤ (T.map e).card + 1 := Finset.card_insert_le 0 _
      _ = T.card + 1 := by simp [T, e]
      _ = B n + 1 := by rfl

  have hS_le_A1 (n : ℕ) :
      ((Finset.range (n + 1)).filter (fun k => s k = d)).card ≤ A n + 1 := by
    calc
      ((Finset.range (n + 1)).filter (fun k => s k = d)).card
          ≤ (insert n ((Finset.range n).filter (fun k => s k = d))).card := by
              apply Finset.card_le_card
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_range] at hk
              by_cases hkn : k = n
              · simp [hkn]
              · have hkin : k ∈ ((Finset.range n).filter (fun k => s k = d)) := by
                  simp only [Finset.mem_filter, Finset.mem_range]
                  exact ⟨by omega, hk.2⟩
                simp [hkin]
      _ ≤ ((Finset.range n).filter (fun k => s k = d)).card + 1 :=
            Finset.card_insert_le _ _
      _ = A n + 1 := rfl

  have hAB1 (n : ℕ) : A n ≤ B n + 1 := by
    calc A n ≤ ((Finset.range (n + 1)).filter (fun k => s k = d)).card := hS_sub n
         _ ≤ B n + 1 := hS_le_B1 n
  have hBA1 (n : ℕ) : B n ≤ A n + 1 := by
    calc B n ≤ ((Finset.range (n + 1)).filter (fun k => s k = d)).card := hB_le_S n
         _ ≤ A n + 1 := hS_le_A1 n

  have hcard_abs (n : ℕ) : |(A n : ℝ) - (B n : ℝ)| ≤ 1 := by
    have h1 : (A n : ℝ) ≤ (B n : ℝ) + 1 := by exact_mod_cast hAB1 n
    have h2 : (B n : ℝ) ≤ (A n : ℝ) + 1 := by exact_mod_cast hBA1 n
    rw [abs_le]
    constructor <;> linarith

  have hD_bound (n : ℕ) (hn : 0 < n) :
      |(A n : ℝ) / (n : ℝ) - (B n : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [← sub_div, abs_div]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_pos hnR]
    exact div_le_div_of_nonneg_right (hcard_abs n) (le_of_lt hnR)

  -- The O(1/n) discrepancy vanishes, so A and B share the same limit.
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))

  have hD : Tendsto (fun n : ℕ =>
      (A n : ℝ) / (n : ℝ) - (B n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall (fun n => abs_nonneg _)
    · exact eventually_atTop.mpr ⟨1, fun n hn => by
        simpa [Function.comp_def] using hD_bound n (by omega)⟩
    · simpa [one_div] using hinv

  have hcomb := hBtend.add hD
  have hfun : (fun n : ℕ =>
      (B n : ℝ) / (n : ℝ) + ((A n : ℝ) / (n : ℝ) - (B n : ℝ) / (n : ℝ))) =
      (fun n : ℕ => (A n : ℝ) / (n : ℝ)) := by
    funext n
    ring
  rw [hfun] at hcomb
  simpa [A, s] using hcomb

end PiNormalityResearch


-- Conditional sketch: the geometric-orbit equidistribution conjecture remains open.
theorem solution (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d < b) :
    Filter.Tendsto (fun n : ℕ =>
      ((Finset.range n).filter (fun k =>
        Nat.floor (Real.pi * (b : ℝ) ^ k) % b = d)).card / (n : ℝ))
    Filter.atTop (nhds (1 / b)) := by
  apply PiNormalityResearch.simple_of_geometric_orbit Real.pi Real.pi_pos.le b hb d hd
  exact PiNormality.geometric_orbit_equidistributed b hb
