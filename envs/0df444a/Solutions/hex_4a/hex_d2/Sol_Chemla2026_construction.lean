-- Prove2me | solution 1 for Chemla2026.construction
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T18:28:50.393171+00:00
-- url     : https://prove2.me/submissions/e3c5ee3b-31e8-45e0-8f14-94d8d4a68f75

import Mathlib
import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs

namespace Chemla2026
open Finset

lemma le_topIdx {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) : (b i : ℕ) ≤ topIdx b :=
  Finset.le_sup (f := fun i => (b i : ℕ)) (Finset.mem_univ i)

lemma exists_eq_topIdx {N : ℕ} {c : Fin N → ℕ} [NeZero N] (b : Profile c) : ∃ i, (b i : ℕ) = topIdx b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
    Finset.univ_nonempty (fun i => (b i : ℕ))
  exact ⟨i, hi.symm⟩

lemma winProb_nonneg {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) : 0 ≤ winProb b i := by
  unfold winProb; split_ifs <;> positivity

lemma card_top_pos {N : ℕ} {c : Fin N → ℕ} [NeZero N] (b : Profile c) :
    0 < (Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card := by
  obtain ⟨i, hi⟩ := exists_eq_topIdx b
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

lemma sum_winProb {N : ℕ} {c : Fin N → ℕ} [NeZero N] (b : Profile c) : ∑ i, winProb b i = 1 := by
  unfold winProb
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have := card_top_pos b
  field_simp

lemma winProb_le_one {N : ℕ} {c : Fin N → ℕ} [NeZero N] (b : Profile c) (i : Fin N) : winProb b i ≤ 1 := by
  rw [← sum_winProb b]
  exact Finset.single_le_sum (fun j _ => winProb_nonneg b j) (Finset.mem_univ i)

lemma winProb_eq_zero {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) (h : (b i : ℕ) < topIdx b) :
    winProb b i = 0 := by
  unfold winProb; rw [if_neg (by omega)]

/-- The payoff at a profile, written with the top bid. -/
lemma payoff_eq_top {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (b : Profile c) (i : Fin N) :
    payoff η b i = (((c i : ℕ) : ℝ) - (topIdx b : ℝ)) * η * winProb b i := by
  unfold payoff
  by_cases h : (b i : ℕ) = topIdx b
  · rw [h]
  · have : winProb b i = 0 := by unfold winProb; rw [if_neg h]
    rw [this]; ring

/-- Raising bidder `i` strictly above the top bid makes her the unique winner. -/
lemma topIdx_update_gt {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) (r : Fin (c i + 1)) (hr : topIdx b < r) :
    topIdx (Function.update b i r) = r := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (le_topIdx b j).trans hr.le
  · have := le_topIdx (Function.update b i r) i
    simpa using this

lemma winProb_update_gt {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) (r : Fin (c i + 1)) (hr : topIdx b < r) :
    winProb (Function.update b i r) i = 1 := by
  unfold winProb
  rw [topIdx_update_gt b i r hr]
  have hfilter : (Finset.univ.filter fun j => ((Function.update b i r j : Fin _) : ℕ) = r)
      = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hj
      rw [Function.update_of_ne hj] at h
      have := le_topIdx b j
      omega
    · rintro rfl; simp
  simp [hfilter]

lemma payoff_update_gt {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (b : Profile c) (i : Fin N) (r : Fin (c i + 1))
    (hr : topIdx b < r) :
    payoff η (Function.update b i r) i = (((c i : ℕ) : ℝ) - ((r : ℕ) : ℝ)) * η := by
  unfold payoff
  rw [winProb_update_gt b i r hr]; simp

lemma payoff_nonneg {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (hη : 0 ≤ η) (b : Profile c) (i : Fin N) : 0 ≤ payoff η b i := by
  unfold payoff
  have : ((b i : ℕ) : ℝ) ≤ (c i : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (b i).2
  have := winProb_nonneg b i
  apply mul_nonneg (mul_nonneg (by linarith) hη) this

end Chemla2026
namespace Chemla2026
open Finset

lemma floorMap_val (k r : ℕ) (x : Fin (k + 1)) (hr : r ≤ k) :
    ((floorMap k r x : Fin (k + 1)) : ℕ) = max (x : ℕ) r := by
  simp [floorMap, Nat.min_eq_left hr]

/-- A floor at or below the top bid never hurts. -/
lemma floor_gain_nonneg {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (hη : 0 ≤ η) (b : Profile c) (i : Fin N) (r : ℕ)
    (hrc : r ≤ c i) (hrt : r ≤ topIdx b) :
    0 ≤ payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i := by
  by_cases hb : r ≤ (b i : ℕ)
  · have : floorMap (c i) r (b i) = b i := by
      ext; rw [floorMap_val _ _ _ hrc]; omega
    rw [this, Function.update_eq_self]; simp
  · have h0 : payoff η b i = 0 := by
      unfold payoff; rw [winProb_eq_zero b i (by omega)]; ring
    rw [h0, sub_zero]; exact payoff_nonneg η hη _ i

lemma winProb_pair_le {N : ℕ} {c : Fin N → ℕ} [NeZero N] (b : Profile c) (i j : Fin N) (hij : i ≠ j) :
    winProb b i + winProb b j ≤ 1 := by
  rw [← sum_winProb b]
  have : ∑ k ∈ ({i, j} : Finset (Fin N)), winProb b k = winProb b i + winProb b j :=
    Finset.sum_pair hij
  rw [← this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun k _ _ => winProb_nonneg b k)

/-- The sum of the gains of two bidders from a floor `r` above the top bid:
`G_1 + G_2 ≥ (2q - x) η` with `q = m - r`, `x = m - H/η`. -/
lemma floor_gain_pair {N : ℕ} {c : Fin N → ℕ} [NeZero N] (η : ℝ) (hη : 0 ≤ η) (b : Profile c) (i j : Fin N)
    (hij : i ≠ j) (m r : ℕ) (hmi : m ≤ c i) (hmj : m ≤ c j) (hrm : r ≤ m)
    (hrt : topIdx b < r) :
    (2 * ((m : ℝ) - r) - ((m : ℝ) - topIdx b)) * η ≤
      (payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i) +
      (payoff η (Function.update b j (floorMap (c j) r (b j))) j - payoff η b j) := by
  have key : ∀ k : Fin N, m ≤ c k →
      payoff η (Function.update b k (floorMap (c k) r (b k))) k =
        (((c k : ℕ) : ℝ) - (r : ℝ)) * η := by
    intro k hk
    have hv : ((floorMap (c k) r (b k) : Fin _) : ℕ) = r := by
      rw [floorMap_val _ _ _ (by omega)]; have := le_topIdx b k; omega
    rw [payoff_update_gt η b k _ (by rw [hv]; exact hrt), hv]
  rw [key i hmi, key j hmj, payoff_eq_top, payoff_eq_top]
  have hpi := winProb_nonneg b i
  have hpj := winProb_nonneg b j
  have hpair := winProb_pair_le b i j hij
  have hci : (m : ℝ) ≤ c i := by exact_mod_cast hmi
  have hcj : (m : ℝ) ≤ c j := by exact_mod_cast hmj
  have hrm' : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have hrt' : (topIdx b : ℝ) < r := by exact_mod_cast hrt
  have hx : 0 < (m : ℝ) - topIdx b := by linarith
  have h1 : ((c i : ℝ) - topIdx b) * winProb b i ≤ ((c i : ℝ) - m) + ((m : ℝ) - topIdx b) * winProb b i := by
    have := winProb_le_one b i; nlinarith
  have h2 : ((c j : ℝ) - topIdx b) * winProb b j ≤ ((c j : ℝ) - m) + ((m : ℝ) - topIdx b) * winProb b j := by
    have := winProb_le_one b j; nlinarith
  have h3 : ((m : ℝ) - topIdx b) * winProb b i + ((m : ℝ) - topIdx b) * winProb b j ≤
      (m : ℝ) - topIdx b := by nlinarith
  have : (2 * ((m : ℝ) - r) - ((m : ℝ) - topIdx b)) ≤
      (((c i : ℝ) - r) - ((c i : ℝ) - topIdx b) * winProb b i) +
      (((c j : ℝ) - r) - ((c j : ℝ) - topIdx b) * winProb b j) := by linarith
  nlinarith

end Chemla2026
namespace Chemla2026
open Finset

lemma sum_two_mul_range (k : ℕ) : ∑ l ∈ range k, (2 * (l : ℝ)) = (k : ℝ) ^ 2 - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Pointwise averaged floor gain over the thresholds `q ∈ {α, …, m-1}` (floors `m - q`). -/
lemma floor_gain_avg {n : ℕ} {c : Fin (n + 2) → ℕ} (η : ℝ) (hη : 0 ≤ η) (b : Profile c) (m α : ℕ)
    (hm0 : m ≤ c 0) (hm1 : m ≤ c 1) :
    η * ((α : ℝ) - 1) * ((m - topIdx b : ℕ) - (α : ℝ)) ≤
      ∑ q ∈ Ico α m,
        ((payoff η (Function.update b 0 (floorMap (c 0) (m - q) (b 0))) 0 - payoff η b 0) +
         (payoff η (Function.update b 1 (floorMap (c 1) (m - q) (b 1))) 1 - payoff η b 1)) ∨
    (m - topIdx b : ℕ) ≤ α := by
  by_cases hX : (m - topIdx b : ℕ) ≤ α
  · exact Or.inr hX
  left
  push Not at hX
  set X := m - topIdx b with hXdef
  have hXm : X ≤ m := by omega
  have htop : topIdx b < m := by omega
  -- termwise lower bound
  have hterm : ∀ q ∈ Ico α m,
      (if q < X then (2 * (q : ℝ) - X) * η else 0) ≤
        ((payoff η (Function.update b 0 (floorMap (c 0) (m - q) (b 0))) 0 - payoff η b 0) +
         (payoff η (Function.update b 1 (floorMap (c 1) (m - q) (b 1))) 1 - payoff η b 1)) := by
    intro q hq
    rw [mem_Ico] at hq
    split_ifs with hqX
    · have := floor_gain_pair η hη b 0 1 (by simp) m (m - q) hm0 hm1 (by omega) (by omega)
      have e1 : ((m - q : ℕ) : ℝ) = (m : ℝ) - q := by rw [Nat.cast_sub (by omega)]
      have e2 : ((X : ℕ) : ℝ) = (m : ℝ) - topIdx b := by rw [hXdef, Nat.cast_sub htop.le]
      rw [e1] at this; rw [e2]; linarith
    · exact add_nonneg
        (floor_gain_nonneg η hη b 0 (m - q) (by omega) (by omega))
        (floor_gain_nonneg η hη b 1 (m - q) (by omega) (by omega))
  refine le_trans ?_ (sum_le_sum hterm)
  rw [← sum_filter]
  have hfilt : (Ico α m).filter (fun q => q < X) = Ico α X := by
    ext q; simp only [mem_filter, mem_Ico]; omega
  rw [hfilt, sum_Ico_eq_sum_range]
  have : ∑ l ∈ range (X - α), (2 * ((α + l : ℕ) : ℝ) - X) * η =
      η * (∑ l ∈ range (X - α), (2 * (l : ℝ)) + ((X - α : ℕ) : ℝ) * (2 * α - X)) := by
    rw [mul_add, mul_sum]
    rw [show ((X - α : ℕ) : ℝ) * (2 * α - X) = ∑ _l ∈ range (X - α), ((2 * α - X : ℝ)) by
      rw [sum_const, card_range, nsmul_eq_mul]]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro l _; push_cast; ring
  rw [this, sum_two_mul_range, Nat.cast_sub hX.le]
  apply le_of_eq; ring

/-- The shortfall bound `D ≤ a + (M - a)/(a - η) E` in grid units: for `2 ≤ α ≤ m`,
`(α - 1) (D - α η) ≤ (m - α) E`. -/
lemma shortfall_floor_bound {n : ℕ} {c : Fin (n + 2) → ℕ} (η : ℝ) (hη : 0 ≤ η) (μ : Profile c → ℝ) (hμ : IsDist μ)
    (hc : Antitone c) (α : ℕ) (hα1 : 1 ≤ α) (hαm : α ≤ c 1) :
    ((α : ℝ) - 1) * (shortfall η μ (c 1) - α * η) ≤
      ((c 1 : ℝ) - α) * (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1)) := by
  set m := c 1 with hmdef
  have hm0 : m ≤ c 0 := hc (Fin.zero_le _)
  -- floor gains are bounded by the floor gap
  have hle : ∀ (i : Fin (n + 2)) (q : ℕ), q < m →
      swapGain η μ i (floorMap (c i) (m - q)) ≤ floorGap η μ i m := by
    intro i q _
    unfold floorGap
    exact le_ciSup (f := fun r : Fin (m + 1) => swapGain η μ i (floorMap (c i) r))
      (Set.finite_range _).bddAbove ⟨m - q, by omega⟩
  -- per-profile bound
  set S := ∑ b, μ b * max (((m - topIdx b : ℕ) : ℝ) - α) 0 with hS
  have hD : shortfall η μ m ≤ α * η + η * S := by
    unfold shortfall
    rw [hS, mul_sum]
    have : α * η = ∑ b, μ b * (α * η) := by rw [← sum_mul, hμ.2, one_mul]
    rw [this, ← sum_add_distrib]
    apply sum_le_sum; intro b _
    have hX : max ((m : ℝ) * η - (topIdx b : ℝ) * η) 0 ≤ ((m - topIdx b : ℕ) : ℝ) * η := by
      apply max_le
      · rw [← sub_mul]; apply mul_le_mul_of_nonneg_right _ hη
        rcases le_total m (topIdx b) with h | h
        · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h
        · rw [Nat.cast_sub h]
      · positivity
    have h2 : ((m - topIdx b : ℕ) : ℝ) * η ≤
        α * η + η * max (((m - topIdx b : ℕ) : ℝ) - α) 0 := by
      have := le_max_left (((m - topIdx b : ℕ) : ℝ) - α) 0
      nlinarith
    calc μ b * max ((m : ℝ) * η - (topIdx b : ℝ) * η) 0
        ≤ μ b * (α * η + η * max (((m - topIdx b : ℕ) : ℝ) - α) 0) :=
          mul_le_mul_of_nonneg_left (hX.trans h2) (hμ.1 b)
      _ = μ b * (α * η) + η * (μ b * max (((m - topIdx b : ℕ) : ℝ) - α) 0) := by ring
  have hG : η * ((α : ℝ) - 1) * S ≤ ((m : ℝ) - α) * (floorGap η μ 0 m + floorGap η μ 1 m) := by
    calc η * ((α : ℝ) - 1) * S
        = ∑ b, μ b * (η * ((α : ℝ) - 1) * max (((m - topIdx b : ℕ) : ℝ) - α) 0) := by
          rw [hS, mul_sum]; apply sum_congr rfl; intro b _; ring
      _ ≤ ∑ b, μ b * ∑ q ∈ Ico α m,
            ((payoff η (Function.update b 0 (floorMap (c 0) (m - q) (b 0))) 0 - payoff η b 0) +
             (payoff η (Function.update b 1 (floorMap (c 1) (m - q) (b 1))) 1 - payoff η b 1)) := by
          apply sum_le_sum; intro b _
          apply mul_le_mul_of_nonneg_left _ (hμ.1 b)
          rcases floor_gain_avg η hη b m α hm0 le_rfl with h | h
          · rcases le_total (((m - topIdx b : ℕ) : ℝ) - α) 0 with h' | h'
            · rw [max_eq_right h', mul_zero]
              apply sum_nonneg; intro q hq; rw [mem_Ico] at hq
              by_cases hqt : m - q ≤ topIdx b
              · exact add_nonneg (floor_gain_nonneg η hη b 0 _ (by omega) hqt)
                  (floor_gain_nonneg η hη b 1 _ (by omega) hqt)
              · exfalso
                have : (m - topIdx b : ℕ) ≤ α := by
                  exact_mod_cast (by linarith : ((m - topIdx b : ℕ) : ℝ) ≤ α)
                omega
            · rw [max_eq_left h']; exact h
          · have : ((m - topIdx b : ℕ) : ℝ) - α ≤ 0 := by
              have : ((m - topIdx b : ℕ) : ℝ) ≤ α := by exact_mod_cast h
              linarith
            rw [max_eq_right this, mul_zero]
            apply sum_nonneg; intro q hq; rw [mem_Ico] at hq
            exact add_nonneg (floor_gain_nonneg η hη b 0 _ (by omega) (by omega))
              (floor_gain_nonneg η hη b 1 _ (by omega) (by omega))
      _ = ∑ q ∈ Ico α m, (swapGain η μ 0 (floorMap (c 0) (m - q)) +
            swapGain η μ 1 (floorMap (c 1) (m - q))) := by
          unfold swapGain
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro q _
          rw [← sum_add_distrib]; apply sum_congr rfl; intro b _; ring
      _ ≤ ∑ q ∈ Ico α m, (floorGap η μ 0 m + floorGap η μ 1 m) := by
          apply sum_le_sum; intro q hq; rw [mem_Ico] at hq
          exact add_le_add (hle 0 q hq.2) (hle 1 q hq.2)
      _ = ((m : ℝ) - α) * (floorGap η μ 0 m + floorGap η μ 1 m) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hαm]
  have hα' : (0 : ℝ) ≤ (α : ℝ) - 1 := by
    have : (1 : ℝ) ≤ α := by exact_mod_cast hα1
    linarith
  nlinarith

end Chemla2026
namespace Chemla2026
open Finset

lemma hM_of_le {M u : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) :
    hM M u = 2 * Real.sqrt (M * u) - u := by
  unfold hM
  have hsq : Real.sqrt u ≤ Real.sqrt M := Real.sqrt_le_sqrt huM
  rw [max_eq_left (by linarith), Real.sqrt_mul (hu.trans huM)]
  have h1 := Real.sq_sqrt (hu.trans huM)
  have h2 := Real.sq_sqrt hu
  nlinarith

lemma hM_of_ge {M u : ℝ} (_hM0 : 0 ≤ M) (huM : M ≤ u) : hM M u = M := by
  unfold hM
  rw [max_eq_right (by linarith [Real.sqrt_le_sqrt huM])]; ring

lemma hM_nonneg {M u : ℝ} (hM0 : 0 ≤ M) : 0 ≤ hM M u := by
  unfold hM
  have h1 := Real.sq_sqrt hM0
  have hs := Real.sqrt_nonneg u
  have hsM := Real.sqrt_nonneg M
  rcases le_total (Real.sqrt M - Real.sqrt u) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

lemma hM_le_two_sqrt {M u : ℝ} (hM0 : 0 ≤ M) (hu : 0 ≤ u) :
    hM M u ≤ 2 * Real.sqrt (M * u) := by
  rcases le_total u M with h | h
  · rw [hM_of_le hu h]; linarith
  · rw [hM_of_ge hM0 h]
    have h1 : Real.sqrt (M * M) ≤ Real.sqrt (M * u) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_mul_self hM0] at h1
    linarith

lemma hM_mono {M u w : ℝ} (_hM0 : 0 ≤ M) (_hu : 0 ≤ u) (huw : u ≤ w) : hM M u ≤ hM M w := by
  unfold hM
  have : max (Real.sqrt M - Real.sqrt w) 0 ≤ max (Real.sqrt M - Real.sqrt u) 0 :=
    max_le_max (by linarith [Real.sqrt_le_sqrt huw]) le_rfl
  have h0 : 0 ≤ max (Real.sqrt M - Real.sqrt w) 0 := le_max_right _ _
  nlinarith

/-- The optimisation step of Theorem 2.1(D): inequality (2) for every grid `d` gives
`D ≤ h_M(E) + 2η`. -/
lemma grid_opt (η D E : ℝ) (m : ℕ) (hη : 0 < η) (hm : 1 ≤ m) (hE : 0 ≤ E)
    (hD : D ≤ m * η)
    (h : ∀ δ : ℕ, 1 ≤ δ → δ ≤ m - 1 → (δ : ℝ) * (D - η - δ * η + E) ≤ ((m : ℝ) - 1) * E) :
    D ≤ hM (m * η) E + 2 * η := by
  set M := (m : ℝ) * η with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hHnn := hM_nonneg (u := E) hM0
  by_cases hm1 : m = 1
  · subst hm1; simp only [Nat.cast_one, one_mul] at hMdef hD; linarith
  have hm2 : 2 ≤ m := by omega
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  rcases eq_or_lt_of_le hE with hE0 | hEpos
  · have := h 1 le_rfl (by omega)
    rw [← hE0] at this hHnn ⊢; simp at this
    rw [show hM M 0 = 0 by unfold hM; simp [Real.sqrt_nonneg, Real.sq_sqrt hM0]]; linarith
  rcases le_total M E with hME | hEM
  · rw [hM_of_ge hM0 hME]; linarith
  rw [hM_of_le hE hEM]
  set L := ((m : ℝ) - 1) * η with hL
  have hLpos : 0 < L := by rw [hL]; nlinarith
  by_cases hEL : E ≤ L
  · set s := Real.sqrt (L * E) with hs
    have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = L * E := Real.sq_sqrt (by positivity)
    have hsL : s ≤ L := by
      rw [hs]; calc Real.sqrt (L * E) ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
        _ = L := Real.sqrt_mul_self hLpos.le
    set δ := ⌈s / η⌉₊ with hδ
    have hδ1 : 1 ≤ δ := Nat.one_le_iff_ne_zero.2 (by
      rw [hδ]; intro h0; rw [Nat.ceil_eq_zero] at h0
      have : 0 < s / η := div_pos hspos hη
      linarith)
    have hδm : δ ≤ m - 1 := by
      rw [hδ, Nat.ceil_le, div_le_iff₀ hη]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; rw [hL] at hsL; linarith
    have hδge : s ≤ δ * η := by
      have := Nat.le_ceil (s / η); rw [← hδ] at this
      rwa [div_le_iff₀ hη] at this
    have hδlt : (δ : ℝ) * η < s + η := by
      have := Nat.ceil_lt_add_one (div_pos hspos hη).le; rw [← hδ] at this
      have := mul_lt_mul_of_pos_right this hη
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this; linarith
    have key := h δ hδ1 hδm
    -- multiply by η: δη (D - η - δη + E) ≤ L E = s²
    have key' : ((δ : ℝ) * η) * (D - η - δ * η + E) ≤ s ^ 2 := by
      rw [hs2, hL]; nlinarith
    have hX : D - η - δ * η + E ≤ s := by
      by_contra hcon; push Not at hcon
      have : s * s < ((δ : ℝ) * η) * (D - η - δ * η + E) := by
        calc s * s < s * (D - η - δ * η + E) := mul_lt_mul_of_pos_left hcon hspos
          _ ≤ ((δ : ℝ) * η) * (D - η - δ * η + E) :=
            mul_le_mul_of_nonneg_right hδge (by linarith)
      nlinarith
    have hsM : s ≤ Real.sqrt (M * E) := Real.sqrt_le_sqrt (by
      have : L ≤ M := by rw [hL, hMdef]; nlinarith
      nlinarith)
    linarith
  · push Not at hEL
    have h1 : Real.sqrt (E * E) ≤ Real.sqrt (M * E) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_mul_self hE] at h1
    have : L = M - η := by rw [hL, hMdef]; ring
    linarith

lemma swapGain_floor_zero {n : ℕ} {c : Fin (n + 2) → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin (n + 2)) :
    swapGain η μ i (floorMap (c i) 0) = 0 := by
  unfold swapGain
  apply sum_eq_zero; intro b _
  have : floorMap (c i) 0 (b i) = b i := by ext; simp [floorMap]
  rw [this, Function.update_eq_self]; ring

lemma floorGap_nonneg {n : ℕ} {c : Fin (n + 2) → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin (n + 2)) (m : ℕ) :
    0 ≤ floorGap η μ i m := by
  unfold floorGap
  have := le_ciSup (f := fun r : Fin (m + 1) => swapGain η μ i (floorMap (c i) r))
    (Set.finite_range _).bddAbove 0
  simp only [Fin.val_zero] at this
  rw [swapGain_floor_zero] at this; exact this

lemma shortfall_le (η : ℝ) (hη : 0 ≤ η) {N : ℕ} {c' : Fin N → ℕ} (μ : Profile c' → ℝ)
    (hμ : IsDist μ) (m : ℕ) : shortfall η μ m ≤ m * η := by
  unfold shortfall
  calc ∑ b, μ b * max ((m : ℝ) * η - (topIdx b : ℝ) * η) 0 ≤ ∑ b, μ b * ((m : ℝ) * η) := by
        apply sum_le_sum; intro b _
        apply mul_le_mul_of_nonneg_left _ (hμ.1 b)
        apply max_le _ (by positivity)
        have : 0 ≤ (topIdx b : ℝ) * η := by positivity
        linarith
    _ = m * η := by rw [← sum_mul, hμ.2, one_mul]

/-- **Theorem 2.1(D)** (discrete bids): on a grid of step `η`, for any number of bidders,
`D ≤ min{M, h_M(E) + 2η} ≤ 2η + 2√(M E)` with `E = e_1 + e_2`. -/
theorem grid_upper_bound {n : ℕ} {c : Fin (n + 2) → ℕ} (hc : Antitone c) (hc1 : 1 ≤ c 1) (η : ℝ) (hη : 0 < η)
    (μ : Profile c → ℝ) (hμ : IsDist μ) :
    shortfall η μ (c 1) ≤
        min ((c 1 : ℝ) * η) (hM ((c 1 : ℝ) * η) (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1)) +
          2 * η) ∧
      min ((c 1 : ℝ) * η) (hM ((c 1 : ℝ) * η) (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1)) +
          2 * η) ≤
        2 * η + 2 * Real.sqrt ((c 1 : ℝ) * η * (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1))) := by
  have hE : 0 ≤ floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1) :=
    add_nonneg (floorGap_nonneg η μ 0 _) (floorGap_nonneg η μ 1 _)
  have hD := shortfall_le η hη.le μ hμ (c 1)
  refine ⟨le_min hD ?_, ?_⟩
  · apply grid_opt η _ _ (c 1) hη hc1 hE hD
    intro δ hδ1 hδm
    have := shortfall_floor_bound η hη.le μ hμ hc (δ + 1) (by omega) (by omega)
    push_cast at this
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have := hM_le_two_sqrt (M := (c 1 : ℝ) * η) (by positivity) hE
    linarith

end Chemla2026
namespace Chemla2026
open intervalIntegral Set

lemma iI (k e : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ k / (1 + t) ^ e) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact pow_ne_zero _ (by linarith [ht.1])

lemma I_succ (m : ℕ) : I (m + 1) = ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) := by
  simp [I]

lemma iI1 (k : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ k / (1 + t)) MeasureTheory.volume 0 1 := by
  simpa using iI k 1

lemma I_add (j : ℕ) (hj : 1 ≤ j) : I j + I (j + 1) = 1 / j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [I_succ, I_succ, ← integral_add (iI1 k) (iI1 (k + 1))]
  have : ∫ t in (0 : ℝ)..1, (t ^ k / (1 + t) + t ^ (k + 1) / (1 + t)) =
      ∫ t in (0 : ℝ)..1, t ^ k := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have : (1 + t) ≠ 0 := by linarith [ht.1]
    field_simp; ring
  rw [this, integral_pow]; push_cast; simp

lemma I_succ_lt (j : ℕ) (hj : 1 ≤ j) : I (j + 1) < I j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [I_succ, I_succ, ← sub_pos, ← integral_sub (iI1 k) (iI1 (k + 1))]
  apply intervalIntegral_pos_of_pos_on ((iI1 k).sub (iI1 (k + 1))) _ zero_lt_one
  intro t ht
  have h1 : 0 < 1 + t := by linarith [ht.1]
  rw [← sub_div]
  apply div_pos _ h1
  have : t ^ k - t ^ (k + 1) = t ^ k * (1 - t) := by ring
  rw [this]; exact mul_pos (pow_pos ht.1 k) (by linarith [ht.2])

lemma I_ge (m : ℕ) (hm : 1 ≤ m) : 1 / (2 * (m : ℝ)) ≤ I m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [I_succ]
  have h : ∫ t in (0 : ℝ)..1, t ^ k / 2 = 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_div, integral_pow]; simp; field_simp
  rw [← h]
  apply integral_mono_on zero_le_one
  · exact ((continuous_pow k).div_const 2).intervalIntegrable 0 1
  · exact iI1 k
  intro t ht
  have h1 : 0 < 1 + t := by linarith [ht.1]
  rw [div_le_div_iff₀ (by norm_num) h1]
  have := pow_nonneg ht.1 k
  nlinarith [ht.2]

lemma I_le (m : ℕ) (hm : 2 ≤ m) : I m ≤ 1 / (2 * ((m : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [I_succ]
  have h : ∫ t in (0 : ℝ)..1, t ^ k / 2 = 1 / (2 * (((k + 2 : ℕ) : ℝ) - 1)) := by
    rw [intervalIntegral.integral_div, integral_pow]; simp
    rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]; field_simp
  rw [← h]
  apply integral_mono_on zero_le_one
  · exact iI1 (k + 1)
  · exact ((continuous_pow k).div_const 2).intervalIntegrable 0 1
  intro t ht
  have h1 : 0 < 1 + t := by linarith [ht.1]
  rw [div_le_div_iff₀ h1 (by norm_num)]
  have := pow_nonneg ht.1 k
  have : t ^ (k + 1) = t ^ k * t := pow_succ t k
  nlinarith [ht.1, ht.2]

lemma I_pos (m : ℕ) (hm : 1 ≤ m) : 0 < I m := by
  have := I_ge m hm
  have : 0 < 1 / (2 * (m : ℝ)) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  linarith

/-- Integration by parts: `∫₀¹ t^m/(1+t)² = m I_m - 1/2`. -/
lemma ibp (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) ^ 2 = m * I m - 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [I_succ]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (k + 1) / (1 + t))
      (((k + 1 : ℕ) : ℝ) * (x ^ k / (1 + x)) - x ^ (k + 1) / (1 + x) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_pow (k + 1) x).div ((hasDerivAt_id x).const_add 1) h1)
    have h2 : HasDerivAt (fun t : ℝ => t ^ (k + 1) / (1 + t))
        ((((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) * (1 + x) - x ^ (k + 1) * 1) / (1 + x) ^ 2) x :=
      this
    convert h2 using 1
    rw [Nat.add_sub_cancel]
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ =>
      ((k + 1 : ℕ) : ℝ) * (x ^ k / (1 + x)) - x ^ (k + 1) / (1 + x) ^ 2) MeasureTheory.volume 0 1 :=
    ((iI1 k).const_mul _).sub (iI (k + 1) 2)
  have := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [integral_sub ((iI1 k).const_mul _) (iI (k + 1) 2), integral_const_mul] at this
  norm_num at this
  push_cast at this ⊢
  linarith

/-- Chebyshev's sum inequality for the weights `t^{m-1}/(1+t)` and the increasing
`t/(1+t)`: `K_m I_{m+1} ≤ K_{m+1} I_m`. -/
lemma cheb (m : ℕ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, t ^ m / (1 + t) ^ 2) * I (m + 1) ≤
      (∫ t in (0 : ℝ)..1, t ^ (m + 1) / (1 + t) ^ 2) * I m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [I_succ, I_succ]
  set A := ∫ t in (0 : ℝ)..1, t ^ k / (1 + t) with hA
  set B := ∫ t in (0 : ℝ)..1, t ^ (k + 1) / (1 + t) with hB
  set K := ∫ t in (0 : ℝ)..1, t ^ (k + 1) / (1 + t) ^ 2 with hK
  set K' := ∫ t in (0 : ℝ)..1, t ^ (k + 2) / (1 + t) ^ 2 with hK'
  -- inner inequality for each s
  have inner : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ K' - s * K - s / (1 + s) * B + s * (s / (1 + s)) * A := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hrepr : ∫ t in (0 : ℝ)..1, (t ^ (k + 2) / (1 + t) ^ 2 - s * (t ^ (k + 1) / (1 + t) ^ 2) -
        s / (1 + s) * (t ^ (k + 1) / (1 + t)) + s * (s / (1 + s)) * (t ^ k / (1 + t))) =
        K' - s * K - s / (1 + s) * B + s * (s / (1 + s)) * A := by
      rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
        integral_const_mul]
      · exact iI _ _
      · exact (iI _ _).const_mul _
      · exact (iI _ _).sub ((iI _ _).const_mul _)
      · exact (iI1 _).const_mul _
      · exact ((iI _ _).sub ((iI _ _).const_mul _)).sub ((iI1 _).const_mul _)
      · exact (iI1 _).const_mul _
    rw [← hrepr]
    apply integral_nonneg zero_le_one
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have : t ^ (k + 2) / (1 + t) ^ 2 - s * (t ^ (k + 1) / (1 + t) ^ 2) -
        s / (1 + s) * (t ^ (k + 1) / (1 + t)) + s * (s / (1 + s)) * (t ^ k / (1 + t)) =
        t ^ k / (1 + t) * ((t - s) * (t / (1 + t) - s / (1 + s))) := by
      field_simp; ring
    rw [this]
    apply mul_nonneg (div_nonneg (pow_nonneg ht.1 k) h1t.le)
    have : t / (1 + t) - s / (1 + s) = (t - s) / ((1 + t) * (1 + s)) := by field_simp; ring
    rw [this, ← mul_div_assoc]
    exact div_nonneg (mul_self_nonneg _) (by positivity)
  -- outer integral
  have houter : 0 ≤ ∫ s in (0 : ℝ)..1, (s ^ k / (1 + s)) *
      (K' - s * K - s / (1 + s) * B + s * (s / (1 + s)) * A) := by
    apply integral_nonneg zero_le_one
    intro s hs
    exact mul_nonneg (div_nonneg (pow_nonneg hs.1 k) (by linarith [hs.1])) (inner s hs)
  have hrepr2 : ∫ s in (0 : ℝ)..1, (s ^ k / (1 + s)) *
      (K' - s * K - s / (1 + s) * B + s * (s / (1 + s)) * A) =
      ∫ s in (0 : ℝ)..1, (K' * (s ^ k / (1 + s)) - K * (s ^ (k + 1) / (1 + s)) -
        B * (s ^ (k + 1) / (1 + s) ^ 2) + A * (s ^ (k + 2) / (1 + s) ^ 2)) := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have : (1 + s) ≠ 0 := by linarith [hs.1]
    simp only
    field_simp; ring
  rw [hrepr2, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at houter
  · rw [← hA, ← hB, ← hK, ← hK'] at houter
    nlinarith
  all_goals first
    | exact (iI1 _).const_mul _
    | exact (iI _ _).const_mul _
    | exact ((iI1 _).const_mul _).sub ((iI1 _).const_mul _)
    | exact (((iI1 _).const_mul _).sub ((iI1 _).const_mul _)).sub ((iI _ _).const_mul _)

/-- Properties of the cutoffs `a_m = η / (2 I_m)`: `(m-1)η ≤ a_m ≤ mη` and
`0 < a_{m+1} - a_m ≤ η`. -/
theorem cutoff_props (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) - 1) * η ≤ cutoff η m ∧ cutoff η m ≤ m * η ∧
      0 < cutoff η (m + 1) - cutoff η m ∧ cutoff η (m + 1) - cutoff η m ≤ η := by
  have hI := I_pos m hm
  have hI' := I_pos (m + 1) (by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold cutoff
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hm with h | h
    · subst h; simp; positivity
    · have := I_le m (by omega)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast h
        linarith
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
  · have := I_ge m hm
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · have := I_succ_lt m hm
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hc := cheb m hm
    have h1 := ibp m hm
    have h2 := ibp (m + 1) (by omega)
    rw [h1, h2] at hc
    push_cast at hc
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    nlinarith

end Chemla2026
namespace Chemla2026
open Finset

/-- Two-bidder payoff of a bid index `x` against a rival index `y`. -/
noncomputable def pay (J : ℕ) (η : ℝ) (x y : ℕ) : ℝ :=
  ((J : ℝ) - x) * η * (if y < x then 1 else if x = y then 1 / 2 else 0)

lemma topIdx_two {J : ℕ} (b : Profile (fun _ : Fin 2 => J)) :
    topIdx b = max (b 0 : ℕ) (b 1 : ℕ) := by
  unfold topIdx
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by rfl, Finset.sup_insert, Finset.sup_singleton]

lemma payoff_two_zero {J : ℕ} (η : ℝ) (b : Profile (fun _ : Fin 2 => J)) :
    payoff η b 0 = pay J η (b 0) (b 1) := by
  unfold payoff pay winProb
  rw [topIdx_two]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rcases lt_trichotomy (b 0 : ℕ) (b 1 : ℕ) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), if_neg (by omega), if_pos h]
    have : (Finset.univ.filter fun j : Fin 2 => ((b j : Fin _) : ℕ) = max (b 0 : ℕ) (b 1)) =
        {0, 1} := by
      rw [huniv]; ext j; fin_cases j <;> simp [h]
    rw [this]; simp
  · rw [if_pos (by omega), if_pos h]
    have : (Finset.univ.filter fun j : Fin 2 => ((b j : Fin _) : ℕ) = max (b 0 : ℕ) (b 1)) =
        {0} := by
      rw [huniv]; ext j; fin_cases j <;> simp <;> omega
    rw [this]; simp

lemma payoff_two_one {J : ℕ} (η : ℝ) (b : Profile (fun _ : Fin 2 => J)) :
    payoff η b 1 = pay J η (b 1) (b 0) := by
  unfold payoff pay winProb
  rw [topIdx_two]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rcases lt_trichotomy (b 1 : ℕ) (b 0 : ℕ) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), if_neg (by omega), if_pos h]
    have : (Finset.univ.filter fun j : Fin 2 => ((b j : Fin _) : ℕ) = max (b 0 : ℕ) (b 1)) =
        {0, 1} := by
      rw [huniv]; ext j; fin_cases j <;> simp [h]
    rw [this]; simp
  · rw [if_pos (by omega), if_pos h]
    have : (Finset.univ.filter fun j : Fin 2 => ((b j : Fin _) : ℕ) = max (b 0 : ℕ) (b 1)) =
        {1} := by
      rw [huniv]; ext j; fin_cases j <;> simp <;> omega
    rw [this]; simp

lemma sum_profile_two {J : ℕ} (F : Profile (fun _ : Fin 2 => J) → ℝ) :
    ∑ b, F b = ∑ x : Fin (J + 1), ∑ y : Fin (J + 1), F ![x, y] := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin (J + 1)))
  intro b
  congr 1
  ext i; fin_cases i <;> rfl

lemma pay_add {J : ℕ} (η : ℝ) (hη : 0 ≤ η) (x y : ℕ) (hx : x ≤ J) (hy : y ≤ J) :
    pay J η x y + pay J η y x = max ((J : ℝ) * η - (max x y : ℕ) * η) 0 := by
  unfold pay
  have hm : ((max x y : ℕ) : ℝ) ≤ J := by exact_mod_cast max_le hx hy
  rw [max_eq_left (by nlinarith)]
  rcases lt_trichotomy x y with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, max_eq_right h.le]; ring
  · subst h; simp; ring
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), max_eq_left h.le]; ring

end Chemla2026
namespace Chemla2026
open Finset

/-- Expected payoff of the bid index `d` against an independent rival drawing from `p`. -/
noncomputable def Uf (J : ℕ) (η : ℝ) (p : Fin (J + 1) → ℝ) (d : ℕ) : ℝ :=
  ∑ y : Fin (J + 1), p y * pay J η d y

lemma update_two_zero {J : ℕ} (x y d : Fin (J + 1)) :
    Function.update (![x, y] : Profile (fun _ : Fin 2 => J)) 0 d = ![d, y] := by
  ext i; fin_cases i <;> rfl

lemma update_two_one {J : ℕ} (x y d : Fin (J + 1)) :
    Function.update (![x, y] : Profile (fun _ : Fin 2 => J)) 1 d = ![x, d] := by
  ext i; fin_cases i <;> rfl

/-- Independent symmetric bids: if no bid earns more than `A` against the rival's law, the swap
gap of each bidder is at most `∑ p_x (A - U_x)`, and the shortfall is `2 ∑ p_x U_x`. -/
theorem indep_bounds {J : ℕ} (η : ℝ) (hη : 0 ≤ η) (p : Fin (J + 1) → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (A : ℝ) (hU : ∀ d : Fin (J + 1), Uf J η p d ≤ A) :
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤
      ∑ x, p x * (A - Uf J η p x) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤
      ∑ x, p x * (A - Uf J η p x) ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J =
      2 * ∑ x, p x * Uf J η p x := by
  refine ⟨⟨fun b => mul_nonneg (hp0 _) (hp0 _), ?_⟩, ?_, ?_, ?_⟩
  · rw [sum_profile_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [← mul_sum, hp1, mul_one, hp1]
  · apply ciSup_le; intro φ
    unfold swapGain
    rw [sum_profile_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, update_two_zero, payoff_two_zero]
    apply sum_le_sum; intro x _
    calc ∑ y, p x * p y * (pay J η (φ x) y - pay J η x y)
        = p x * (Uf J η p (φ x) - Uf J η p x) := by
          unfold Uf; rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl; intro y _; ring
      _ ≤ p x * (A - Uf J η p x) := mul_le_mul_of_nonneg_left (by linarith [hU (φ x)]) (hp0 x)
  · apply ciSup_le; intro φ
    unfold swapGain
    rw [sum_profile_two, sum_comm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, update_two_one, payoff_two_one]
    apply sum_le_sum; intro y _
    calc ∑ x, p x * p y * (pay J η (φ y) x - pay J η y x)
        = p y * (Uf J η p (φ y) - Uf J η p y) := by
          unfold Uf; rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl; intro x _; ring
      _ ≤ p y * (A - Uf J η p y) := mul_le_mul_of_nonneg_left (by linarith [hU (φ y)]) (hp0 y)
  · unfold shortfall
    rw [sum_profile_two]
    have : ∀ x y : Fin (J + 1), p (![x, y] 0) * p (![x, y] 1) *
        max ((J : ℝ) * η - (topIdx (![x, y] : Profile (fun _ : Fin 2 => J)) : ℝ) * η) 0 =
        p x * (p y * pay J η x y) + p y * (p x * pay J η y x) := by
      intro x y
      rw [topIdx_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← pay_add η hη x y (Nat.lt_succ_iff.mp x.2) (Nat.lt_succ_iff.mp y.2)]; ring
    simp_rw [this, sum_add_distrib]
    rw [sum_comm (f := fun x y => p y * (p x * pay J η y x))]
    rw [two_mul]; unfold Uf; simp_rw [mul_sum]

end Chemla2026
namespace Chemla2026
open Finset

/-- `U` for a law given by cumulative values `C` (`p_y = C(y+1) - C(y)`, `C 0 = 0`):
`U(d) = (J - d) η (C d + C (d+1)) / 2`. -/
lemma Uf_cum {J : ℕ} (η : ℝ) (C : ℕ → ℝ) (hC0 : C 0 = 0) (d : ℕ) (hd : d ≤ J) :
    Uf J η (fun y : Fin (J + 1) => C (y + 1) - C y) d =
      ((J : ℝ) - d) * η * (C d + C (d + 1)) / 2 := by
  unfold Uf
  rw [Fin.sum_univ_eq_sum_range (fun y => (C (y + 1) - C y) * pay J η d y)]
  have hsplit : ∀ y ∈ range (J + 1), (C (y + 1) - C y) * pay J η d y =
      ((J : ℝ) - d) * η * ((if y < d then C (y + 1) - C y else 0) +
        (if d = y then (C (y + 1) - C y) / 2 else 0)) := by
    intro y _
    unfold pay
    by_cases h1 : y < d
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
    · by_cases h2 : d = y
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]; ring
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]; ring
  rw [sum_congr rfl hsplit, ← mul_sum, sum_add_distrib, ← sum_filter]
  have hf : (range (J + 1)).filter (· < d) = range d := by
    ext y; simp only [mem_filter, mem_range]; omega
  rw [hf, sum_range_sub, hC0, sum_ite_eq (range (J + 1)) d, if_pos (mem_range.2 (by omega))]
  ring

lemma tail_eq {J : ℕ} (m j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjJ : j ≤ J) :
    tail J m j = I j / I m := by
  unfold tail
  by_cases h : j ≤ m
  · have : j = m := le_antisymm h hmj
    subst this; rw [if_pos le_rfl, div_self (I_pos j hm).ne']
  · rw [if_neg h, if_neg (by omega)]

lemma tail_succ_le {J : ℕ} (m j : ℕ) (hm : 1 ≤ m) : tail J m (j + 1) ≤ tail J m j ∧
    0 ≤ tail J m (j + 1) := by
  have hIm := I_pos m hm
  unfold tail
  by_cases h1 : j + 1 ≤ m
  · rw [if_pos h1, if_pos (by omega)]; simp
  by_cases h2 : J < j + 1
  · rw [if_neg h1, if_pos h2]
    refine ⟨?_, le_rfl⟩
    split_ifs
    · norm_num
    · rfl
    · exact div_nonneg (I_pos j (by omega)).le hIm.le
  · rw [if_neg h1, if_neg h2]
    have hpos := I_pos (j + 1) (by omega)
    refine ⟨?_, div_nonneg hpos.le hIm.le⟩
    by_cases h3 : j ≤ m
    · rw [if_pos h3]
      have : j = m := by omega
      subst this
      rw [div_le_one hIm]; exact (I_succ_lt j hm).le
    · rw [if_neg h3, if_neg (by omega)]
      exact div_le_div_of_nonneg_right (I_succ_lt j (by omega)).le hIm.le

/-- The construction_arch of Theorem 2.2(B) for `1 ≤ m ≤ J - 1`: independent bids with swap gaps
at most `a_m² / (2M)` and shortfall at least `2 a_m - a_m² / M`. -/
theorem construction_arch {J : ℕ} (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun y => lawC J m (y + 1) - lawC J m y
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    2 * cutoff η m - cutoff η m ^ 2 / (J * η) ≤
      shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by
  intro p
  have hIm := I_pos m hm
  have hJ1 : 1 ≤ J := by omega
  have hC0 : lawC J m 0 = 0 := by unfold lawC tail; rw [if_neg (by omega), if_pos (by omega)]
  -- nonnegativity and total mass
  have hp0 : ∀ x : Fin (J + 1), 0 ≤ p x := by
    intro x
    have hx := x.2
    show 0 ≤ lawC J m (x + 1) - lawC J m x
    unfold lawC
    have := (tail_succ_le (J := J) m (J - x) hm).1
    rw [show J + 1 - ((x : ℕ) + 1) = J - x by omega, show J + 1 - (x : ℕ) = J - x + 1 by omega]
    linarith
  have hp1 : ∑ x, p x = 1 := by
    show ∑ x : Fin (J + 1), (lawC J m (x + 1) - lawC J m x) = 1
    rw [Fin.sum_univ_eq_sum_range (fun x => lawC J m (x + 1) - lawC J m x), sum_range_sub, hC0]
    unfold lawC tail; rw [Nat.sub_self, if_pos (Nat.zero_le _)]; ring
  -- value of U at each bid
  set a := cutoff η m with ha
  have hU : ∀ x : Fin (J + 1), (x : ℕ) ≠ 0 → Uf J η p x ≤ a ∧
      (p x = 0 ∨ Uf J η p x = a) := by
    intro x hx0
    have hxJ := Nat.lt_succ_iff.mp x.2
    rw [Uf_cum η (lawC J m) hC0 x hxJ]
    unfold lawC
    set j := J - (x : ℕ) with hj
    rw [show J + 1 - (x : ℕ) = j + 1 by omega, show J + 1 - ((x : ℕ) + 1) = j by omega]
    have hjx : ((J : ℝ) - (x : ℕ)) = j := by rw [hj, Nat.cast_sub hxJ]
    rw [hjx]
    have hpx : p x = tail J m j - tail J m (j + 1) := by
      show lawC J m (x + 1) - lawC J m x = _
      unfold lawC
      rw [show J + 1 - ((x : ℕ) + 1) = j by omega, show J + 1 - (x : ℕ) = j + 1 by omega]
    by_cases hjm : j < m
    · have h1 : tail J m j = 1 := by unfold tail; rw [if_pos hjm.le]
      have h2 : tail J m (j + 1) = 1 := by unfold tail; rw [if_pos (show j + 1 ≤ m by omega)]
      rw [h1, h2]
      refine ⟨?_, Or.inl (by rw [hpx, h1, h2]; ring)⟩
      have := (cutoff_props η hη m hm).1
      have : (j : ℝ) ≤ m - 1 := by
        have : j + 1 ≤ m := hjm
        have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
    · push Not at hjm
      have hjJ : j + 1 ≤ J := by omega
      rw [tail_eq m j hm hjm (by omega), tail_eq m (j + 1) hm (by omega) hjJ]
      have hadd := I_add j (by omega)
      have hj0 : (0 : ℝ) < j := by
        have : 1 ≤ j := by omega
        exact_mod_cast this
      have : (j : ℝ) * η * (I (j + 1) / I m + I j / I m) / 2 = a := by
        rw [ha]; unfold cutoff
        rw [← add_div, add_comm (I (j + 1)), hadd]; field_simp
      exact ⟨this.le, Or.inr this⟩
  have hU0 : Uf J η p (0 : Fin (J + 1)) = J * η * (I J / I m) / 2 := by
    rw [Fin.val_zero, Uf_cum η (lawC J m) hC0 0 (Nat.zero_le _)]
    unfold lawC
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, zero_add, Nat.add_sub_cancel]
    rw [tail_eq m J hm (by omega) le_rfl]
    unfold tail; rw [if_neg (by omega), if_pos (by omega)]; ring
  have hp0v : p (0 : Fin (J + 1)) = I J / I m := by
    show lawC J m ((0 : Fin (J + 1)) + 1) - lawC J m (0 : Fin (J + 1)) = _
    rw [Fin.val_zero, zero_add, hC0, sub_zero]
    unfold lawC; rw [show J + 1 - 1 = J by omega, tail_eq m J hm (by omega) le_rfl]
  have hIJ := I_pos J hJ1
  have hIJ1 := I_pos (J + 1) (by omega)
  have haddJ := I_add J hJ1
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hU0le : Uf J η p (0 : Fin (J + 1)) ≤ a := by
    rw [hU0, ha]; unfold cutoff
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (J : ℝ) * I J ≤ 1 := by
      have : I J ≤ 1 / J := by linarith
      rw [le_div_iff₀ hJpos] at this; linarith
    have : J * η * (I J / I m) * (2 * I m) = 2 * η * (J * I J) := by field_simp
    rw [this]; nlinarith
  have hUall : ∀ d : Fin (J + 1), Uf J η p d ≤ a := by
    intro d
    by_cases hd : (d : ℕ) = 0
    · have : d = 0 := Fin.ext hd
      rw [this]; exact hU0le
    · exact (hU d hd).1
  -- the swap-gap sum
  have hs : ∑ x, p x * (a - Uf J η p x) = I J / I m * (a - J * η * (I J / I m) / 2) := by
    rw [Fin.sum_univ_succ]
    have : ∑ i : Fin J, p i.succ * (a - Uf J η p i.succ) = 0 := by
      apply sum_eq_zero; intro i _
      rcases (hU i.succ (by simp)).2 with h | h
      · rw [h, zero_mul]
      · rw [h, sub_self, mul_zero]
    rw [this, add_zero, hp0v, hU0]
  have hsb : I J / I m * (a - J * η * (I J / I m) / 2) ≤ a ^ 2 / (2 * (J * η)) := by
    rw [ha]; unfold cutoff
    have e1 : I J / I m * (η / (2 * I m) - J * η * (I J / I m) / 2) =
        η * (I J * (1 - J * I J)) / (2 * I m ^ 2) := by field_simp
    have e2 : (η / (2 * I m)) ^ 2 / (2 * (J * η)) = η / (8 * J * I m ^ 2) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hJI : (J : ℝ) * I (J + 1) = 1 - J * I J := by
      rw [show I (J + 1) = 1 / J - I J by linarith]; field_simp
    have key : 4 * ((J : ℝ) * I J) * (1 - J * I J) ≤ 1 := by
      nlinarith [sq_nonneg (2 * ((J : ℝ) * I J) - 1)]
    have : η * (I J * (1 - J * I J)) * (8 * J * I m ^ 2) =
        (2 * η * I m ^ 2) * (4 * ((J : ℝ) * I J) * (1 - J * I J)) := by ring
    rw [this]
    have : η * (2 * I m ^ 2) = 2 * η * I m ^ 2 * 1 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  obtain ⟨-, hg0, hg1, hD⟩ := indep_bounds η hη.le p hp0 hp1 a hUall
  refine ⟨hp0, hp1, hg0.trans (hs ▸ hsb), hg1.trans (hs ▸ hsb), ?_⟩
  rw [hD]
  have : ∑ x, p x * Uf J η p x = a - ∑ x, p x * (a - Uf J η p x) := by
    have : ∑ x, p x * (a - Uf J η p x) = a * ∑ x, p x - ∑ x, p x * Uf J η p x := by
      rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro x _; ring
    rw [this, hp1]; ring
  rw [this, hs]
  have : a ^ 2 / (J * η) = 2 * (a ^ 2 / (2 * (J * η))) := by field_simp
  rw [this]; linarith

end Chemla2026
namespace Chemla2026
open Finset

lemma Uf_point {J : ℕ} (η : ℝ) (k : Fin (J + 1)) (d : ℕ) :
    Uf J η (fun x => if x = k then 1 else 0) d = pay J η d k := by
  unfold Uf; simp

lemma sum_point {J : ℕ} (k : Fin (J + 1)) (f : Fin (J + 1) → ℝ) :
    ∑ x, (if x = k then (1 : ℝ) else 0) * f x = f k := by simp

lemma pay_le {J : ℕ} (η : ℝ) (hη : 0 ≤ η) (d y : ℕ) (hd : d ≤ J) : pay J η d y ≤ ((J : ℝ) - d) * η := by
  unfold pay
  have : (0 : ℝ) ≤ ((J : ℝ) - d) * η := mul_nonneg (by
    have : (d : ℝ) ≤ J := by exact_mod_cast hd
    linarith) hη
  split_ifs <;> nlinarith

/-- Both bidders bid zero: swap gaps at most `M/2` and shortfall `M`. -/
theorem zero_bids {J : ℕ} (η : ℝ) (hη : 0 < η) :
    let p : Fin (J + 1) → ℝ := fun x => if x = 0 then 1 else 0
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ J * η / 2 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ J * η / 2 ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = J * η := by
  intro p
  have hU : ∀ d : Fin (J + 1), Uf J η p d ≤ J * η := by
    intro d
    rw [Uf_point]
    have := pay_le η hη.le d ((0 : Fin (J + 1)) : ℕ) (Nat.lt_succ_iff.mp d.2)
    have : (0 : ℝ) ≤ (d : ℕ) := by positivity
    nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := indep_bounds η hη.le p (fun x => by simp only [p]; split_ifs <;> norm_num)
    (by simp [p]) (J * η) hU
  have hval : ∑ x, p x * (J * η - Uf J η p x) = J * η / 2 := by
    simp only [p]; rw [sum_point, Uf_point]; unfold pay; simp; ring
  refine ⟨h1, hval ▸ h2, hval ▸ h3, ?_⟩
  rw [h4]; simp only [p]; rw [sum_point, Uf_point]; unfold pay; simp; ring

/-- Both bidders bid `M - 2η`: a pure Nash equilibrium (zero swap gaps) with shortfall `2η`. -/
theorem pure_nash {J : ℕ} (η : ℝ) (hη : 0 < η) (hJ : 2 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun x => if x = ⟨J - 2, by omega⟩ then 1 else 0
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 = 0 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 = 0 ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = 2 * η := by
  intro p
  have hJ2 : ((J - 2 : ℕ) : ℝ) = J - 2 := by rw [Nat.cast_sub hJ]; norm_num
  have hU : ∀ d : Fin (J + 1), Uf J η p d ≤ η := by
    intro d
    rw [Uf_point]
    unfold pay
    have hd := Nat.lt_succ_iff.mp d.2
    simp only
    split_ifs with h1 h2
    · have : (J : ℝ) - 1 ≤ (d : ℕ) := by
        have : J - 2 + 1 ≤ (d : ℕ) := h1
        have : ((J - 2 + 1 : ℕ) : ℝ) ≤ (d : ℕ) := by exact_mod_cast this
        push_cast [hJ2] at this; linarith
      nlinarith
    · rw [h2, hJ2]; nlinarith
    · simp; linarith
  obtain ⟨h1, h2, h3, h4⟩ := indep_bounds η hη.le p (fun x => by simp only [p]; split_ifs <;> norm_num)
    (by simp [p]) η hU
  have hval : ∑ x, p x * (η - Uf J η p x) = 0 := by
    simp only [p]; rw [sum_point, Uf_point]; unfold pay; simp [hJ2]; ring
  have hnn : ∀ i : Fin 2, 0 ≤ swapGap η (fun b : Profile (fun _ : Fin 2 => J) =>
      p (b 0) * p (b 1)) i := by
    intro i
    unfold swapGap
    have := le_ciSup (f := fun φ : Fin (J + 1) → Fin (J + 1) =>
      swapGain η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) i φ)
      (Set.finite_range _).bddAbove id
    refine le_trans (le_of_eq ?_) this
    unfold swapGain; symm; apply sum_eq_zero; intro b _
    simp
  refine ⟨h1, le_antisymm (hval ▸ h2) (hnn 0), le_antisymm (hval ▸ h3) (hnn 1), ?_⟩
  rw [h4]; simp only [p]; rw [sum_point, Uf_point]; unfold pay; simp [hJ2]; ring

/-- Choice of the cutoff index in the proof of Theorem 2.2(B). -/
lemma select (η : ℝ) (astar : ℝ) (h1 : cutoff η 1 ≤ astar) :
    ∀ k : ℕ, 1 ≤ k → ∃ m, 1 ≤ m ∧ m ≤ k ∧ cutoff η m ≤ astar ∧
      (m = k ∨ astar < cutoff η (m + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, le_rfl, le_rfl, h1, Or.inl rfl⟩
  | succ k hk ih =>
    obtain ⟨m, hm1, hmk, hma, hor⟩ := ih
    by_cases hnext : cutoff η (k + 1) ≤ astar
    · exact ⟨k + 1, by omega, le_rfl, hnext, Or.inl rfl⟩
    · push Not at hnext
      refine ⟨m, hm1, by omega, hma, Or.inr ?_⟩
      rcases hor with h | h
      · subst h; exact hnext
      · exact h

lemma hM_le_self {M u : ℝ} : hM M u ≤ M := by
  unfold hM; nlinarith [sq_nonneg (max (Real.sqrt M - Real.sqrt u) 0)]

lemma key_last (M η am astar : ℝ) (hM0 : 0 < M) (h2η : 2 * η ≤ M)
    (hlow : M - 2 * η ≤ am) (hup : am ≤ M) :
    (2 * astar - astar ^ 2 / M) - (2 * am - am ^ 2 / M) ≤ 2 * η := by
  have e1 : 2 * astar - astar ^ 2 / M = M - (M - astar) ^ 2 / M := by field_simp; ring
  have e2 : 2 * am - am ^ 2 / M = M - (M - am) ^ 2 / M := by field_simp; ring
  rw [e1, e2]
  have h3 : (M - am) ^ 2 / M ≤ 2 * η := by
    rw [div_le_iff₀ hM0]
    have h4 : (M - am) ^ 2 ≤ (2 * η) ^ 2 := by
      have : 0 ≤ M - am := by linarith
      nlinarith
    nlinarith
  have : 0 ≤ (M - astar) ^ 2 / M := by positivity
  linarith

lemma key_gap (M η am astar : ℝ) (hM0 : 0 < M) (h0 : 0 ≤ am) (hle : am ≤ astar)
    (hgap : astar - am ≤ η) :
    (2 * astar - astar ^ 2 / M) - (2 * am - am ^ 2 / M) ≤ 2 * η := by
  have e : (2 * astar - astar ^ 2 / M) - (2 * am - am ^ 2 / M) =
      (astar - am) * (2 - (astar + am) / M) := by field_simp; ring
  rw [e]
  have : 0 ≤ (astar + am) / M := by
    apply div_nonneg _ hM0.le; linarith
  have : 0 ≤ astar - am := by linarith
  nlinarith

/-- The middle case of Theorem 2.2(B): `2ε < M` and `h_M(2ε) > 4η`. -/
lemma grid_lower_mid (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε)
    (hbig : 2 * ε < J * η) (hsmall : 4 * η < hM (J * η) (2 * ε)) :
    ∃ p : Fin (J + 1) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ ε ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ ε ∧
      hM (J * η) (2 * ε) - 2 * η ≤
        shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM0 : 0 < (J : ℝ) * η := by positivity
  set A := Real.sqrt (J * η * (2 * ε)) with hA
  have has2 : A ^ 2 = J * η * (2 * ε) := Real.sq_sqrt (by positivity)
  have has0 : 0 ≤ A := Real.sqrt_nonneg _
  have hHval : hM (J * η) (2 * ε) = 2 * A - 2 * ε := hM_of_le (by linarith) hbig.le
  have hHle2 : hM (J * η) (2 * ε) ≤ 2 * A :=
    hM_le_two_sqrt (M := (J : ℝ) * η) (u := 2 * ε) hM0.le (by linarith)
  have ha1 : cutoff η 1 ≤ A := by
    have := (cutoff_props η hη 1 le_rfl).2.1
    simp only [Nat.cast_one, one_mul] at this; linarith
  obtain ⟨m, hm1, hmk, hma, hor⟩ := select η A ha1 (J - 1) (by omega)
  have hprops := cutoff_props η hη m hm1
  obtain ⟨hp0, hp1, h0, h1, hD⟩ := construction_arch (J := J) η hη m hm1 (by omega)
  set am := cutoff η m with ham
  have ham0 : 0 ≤ am := by
    have : 0 ≤ ((m : ℝ) - 1) * η := mul_nonneg (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith) hη.le
    linarith [hprops.1]
  have hsq : am ^ 2 / (2 * (J * η)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have : am ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ham0 hma 2
    linarith
  refine ⟨_, hp0, hp1, h0.trans hsq, h1.trans hsq, le_trans ?_ hD⟩
  rw [hHval]
  have h2e : 2 * ε = A ^ 2 / (J * η) := by rw [has2]; field_simp
  rw [h2e]
  have key : (2 * A - A ^ 2 / (J * η)) - (2 * am - am ^ 2 / (J * η)) ≤ 2 * η := by
    rcases hor with h | h
    · have h1' := hprops.1
      have hm2 : ((m : ℝ) - 1) = J - 2 := by
        rw [h, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hm2] at h1'
      have h2' := hprops.2.1
      have hmJ : (m : ℝ) ≤ J := by exact_mod_cast (by omega : m ≤ J)
      have hup : am ≤ J * η := le_trans h2' (mul_le_mul_of_nonneg_right hmJ hη.le)
      have h2η : 2 * η ≤ J * η := mul_le_mul_of_nonneg_right hJ' hη.le
      exact key_last _ _ _ _ hM0 h2η (by linarith) hup
    · exact key_gap _ _ _ _ hM0 ham0 hma (by linarith [hprops.2.2.2])
  linarith

/-- **Theorem 2.2(B), lower bound**: for every `ε ≥ 0` there are independent (identically
distributed) grid bids with swap gaps at most `ε` and shortfall at least
`max{2η, h_M(2ε) - 2η}`. -/
theorem grid_lower (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ p : Fin (J + 1) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ ε ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ ε ∧
      max (2 * η) (hM (J * η) (2 * ε) - 2 * η) ≤
        shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM0 : 0 < (J : ℝ) * η := by positivity
  have hHle : hM (J * η) (2 * ε) ≤ J * η := hM_le_self
  have h2η : 2 * η ≤ J * η := mul_le_mul_of_nonneg_right hJ' hη.le
  by_cases hbig : (J : ℝ) * η ≤ 2 * ε
  · obtain ⟨-, h0, h1, hD⟩ := zero_bids (J := J) η hη
    refine ⟨fun x => if x = 0 then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num,
      by simp, h0.trans (by linarith), h1.trans (by linarith), ?_⟩
    rw [hD]; apply max_le <;> linarith
  by_cases hsmall : hM (J * η) (2 * ε) ≤ 4 * η
  · obtain ⟨-, h0, h1, hD⟩ := pure_nash (J := J) η hη hJ
    refine ⟨fun x => if x = ⟨J - 2, by omega⟩ then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, by simp, h0.le.trans hε, h1.le.trans hε, ?_⟩
    rw [hD]; apply max_le <;> linarith
  push Not at hbig hsmall
  obtain ⟨p, hp0, hp1, h0, h1, hD⟩ := grid_lower_mid J hJ η hη ε hε hbig hsmall
  exact ⟨p, hp0, hp1, h0, h1, (max_eq_right (by linarith)).le.trans hD⟩

end Chemla2026
namespace Chemla2026
open Finset

lemma floorGap_le_swapGap {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin N)
    (m : ℕ) : floorGap η μ i m ≤ swapGap η μ i := by
  unfold floorGap swapGap
  apply ciSup_le; intro r
  exact le_ciSup (f := fun φ => swapGain η μ i φ) (Set.finite_range _).bddAbove _

lemma isDist_prod {J : ℕ} (p : Fin (J + 1) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) := by
  refine ⟨fun b => mul_nonneg (hp0 _) (hp0 _), ?_⟩
  rw [sum_profile_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [← mul_sum, hp1, mul_one, hp1]

/-- Every feasible two-bidder grid distribution obeys the upper bound of Theorem 2.2(B). -/
lemma feasible_le (J : ℕ) (hJ : 1 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ)
    (μ : Profile (fun _ : Fin 2 => J) → ℝ) (hμ : IsDist μ) (h0 : swapGap η μ 0 ≤ ε)
    (h1 : swapGap η μ 1 ≤ ε) :
    shortfall η μ J ≤ min ((J : ℝ) * η) (hM (J * η) (2 * ε) + 2 * η) := by
  have hb := (grid_upper_bound (n := 0) (c := fun _ => J) (fun _ _ _ => le_rfl) hJ η hη μ hμ).1
  have hE0 : 0 ≤ floorGap η μ 0 J + floorGap η μ 1 J :=
    add_nonneg (floorGap_nonneg (n := 0) (c := fun _ => J) η μ 0 J)
      (floorGap_nonneg (n := 0) (c := fun _ => J) η μ 1 J)
  have hE : floorGap η μ 0 J + floorGap η μ 1 J ≤ 2 * ε := by
    have := floorGap_le_swapGap η μ 0 J
    have := floorGap_le_swapGap η μ 1 J
    linarith
  have hmono := hM_mono (M := (J : ℝ) * η) (by positivity) hE0 hE
  refine hb.trans (min_le_min le_rfl (by linarith))

/-- **Theorem 2.2(B)** (bounds on the grid, two bidders of value `M = Jη`, `J ≥ 2`):
`max{2η, h_M(2ε) - 2η} ≤ F_η(ε) ≤ min{M, h_M(2ε) + 2η}`, and the supremum defining `F_η(ε)`
is attained. -/
theorem grid_frontier_bounds (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    max (2 * η) (hM (J * η) (2 * ε) - 2 * η) ≤ gridFrontier J η ε ∧
    gridFrontier J η ε ≤ min ((J : ℝ) * η) (hM (J * η) (2 * ε) + 2 * η) ∧
    ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧ swapGap η μ 0 ≤ ε ∧
      swapGap η μ 1 ≤ ε ∧ shortfall η μ J = gridFrontier J η ε := by
  set S := {D : ℝ | ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧ swapGap η μ 0 ≤ ε ∧
    swapGap η μ 1 ≤ ε ∧ D = shortfall η μ J} with hS
  have hF : gridFrontier J η ε = sSup S := rfl
  obtain ⟨p, hp0, hp1, h0, h1, hD⟩ := grid_lower J hJ η hη ε hε
  have hmem : shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J ∈ S :=
    ⟨_, isDist_prod p hp0 hp1, h0, h1, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hub : ∀ D ∈ S, D ≤ min ((J : ℝ) * η) (hM (J * η) (2 * ε) + 2 * η) := by
    rintro D ⟨μ, hμ, hμ0, hμ1, rfl⟩
    exact feasible_le J (by omega) η hη ε μ hμ hμ0 hμ1
  have hbdd : BddAbove S := ⟨_, hub⟩
  refine ⟨hD.trans (le_csSup hbdd hmem), csSup_le hne hub, ?_⟩
  -- attainment by compactness
  set K : Set (Profile (fun _ : Fin 2 => J) → ℝ) :=
    {μ | IsDist μ ∧ swapGap η μ 0 ≤ ε ∧ swapGap η μ 1 ≤ ε} with hK
  have hSK : S = (fun μ => shortfall η μ J) '' K := by
    ext D; constructor
    · rintro ⟨μ, h1, h2, h3, rfl⟩; exact ⟨μ, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨μ, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨μ, h1, h2, h3, rfl⟩
  have hgain : ∀ (i : Fin 2) (φ : Fin (J + 1) → Fin (J + 1)),
      Continuous fun μ : Profile (fun _ : Fin 2 => J) → ℝ => swapGain η μ i φ := by
    intro i φ
    unfold swapGain
    exact continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const
  have hgap : ∀ i : Fin 2, {μ : Profile (fun _ : Fin 2 => J) → ℝ | swapGap η μ i ≤ ε} =
      ⋂ φ : Fin (J + 1) → Fin (J + 1), {μ | swapGain η μ i φ ≤ ε} := by
    intro i; ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    unfold swapGap
    exact ciSup_le_iff (Set.finite_range _).bddAbove
  have hclosed : IsClosed K := by
    have e : K = ({μ | ∀ b, 0 ≤ μ b} ∩ {μ | ∑ b, μ b = 1}) ∩
        ({μ | swapGap η μ 0 ≤ ε} ∩ {μ | swapGap η μ 1 ≤ ε}) := by
      ext μ; simp only [hK, IsDist, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [e, hgap 0, hgap 1]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)
    · exact isClosed_eq (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const
    · exact isClosed_iInter fun φ => isClosed_le (hgain 0 φ) continuous_const
    · exact isClosed_iInter fun φ => isClosed_le (hgain 1 φ) continuous_const
  have hsub : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    rintro μ ⟨⟨hμ0, hμ1⟩, -, -⟩ b -
    refine ⟨hμ0 b, ?_⟩
    rw [← hμ1]
    exact single_le_sum (fun b' _ => hμ0 b') (mem_univ b)
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hcont : Continuous fun μ : Profile (fun _ : Fin 2 => J) → ℝ => shortfall η μ J := by
    unfold shortfall
    exact continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const
  have hSc : IsCompact S := by rw [hSK]; exact hKc.image hcont
  obtain ⟨μ, h1, h2, h3, h4⟩ := hSc.sSup_mem hne
  exact ⟨μ, h1, h2, h3, by rw [hF, ← h4]⟩

/-- `k √(2/k) = √(2k)`. -/
lemma mul_sqrt_two_div (k : ℝ) (hk : 0 < k) : k * Real.sqrt (2 / k) = Real.sqrt (2 * k) := by
  have : Real.sqrt (2 * k) = Real.sqrt (k ^ 2 * (2 / k)) := by congr 1; field_simp
  rw [this, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]

/-- **Counterexample to the conjecture of Ipsen and Skoulakis**: with two bidders of value one
and `ε = η = 1/k`, `2√(2/k) - 4/k ≤ F_{1/k}(1/k) ≤ 2√(2/k)`, so the ratio to `1/k + ε = 2/k`
lies in `[√(2k) - 2, √(2k)]`, and no bound `C (1/k + ε)` holds for all `k ≥ 2`. -/
theorem counterexample :
    (∀ k : ℕ, 2 ≤ k →
      2 * Real.sqrt (2 / k) - 4 / k ≤ gridFrontier k (1 / k) (1 / k) ∧
      gridFrontier k (1 / k) (1 / k) ≤ 2 * Real.sqrt (2 / k) ∧
      Real.sqrt (2 * k) - 2 ≤ gridFrontier k (1 / k) (1 / k) / (2 / k) ∧
      gridFrontier k (1 / k) (1 / k) / (2 / k) ≤ Real.sqrt (2 * k)) ∧
    ¬ ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → gridFrontier k (1 / k) (1 / k) ≤ C * (1 / k + 1 / k) := by
  have per : ∀ k : ℕ, 2 ≤ k →
      2 * Real.sqrt (2 / k) - 4 / k ≤ gridFrontier k (1 / k) (1 / k) ∧
      gridFrontier k (1 / k) (1 / k) ≤ 2 * Real.sqrt (2 / k) ∧
      Real.sqrt (2 * k) - 2 ≤ gridFrontier k (1 / k) (1 / k) / (2 / k) ∧
      gridFrontier k (1 / k) (1 / k) / (2 / k) ≤ Real.sqrt (2 * k) := by
    intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    obtain ⟨hlo, hhi, -⟩ := grid_frontier_bounds k hk (1 / k) (by positivity) (1 / k)
      (by positivity)
    have hM1 : (k : ℝ) * (1 / k) = 1 := by field_simp
    rw [hM1] at hlo hhi
    have h2k : 2 * (1 / (k : ℝ)) = 2 / k := by ring
    rw [h2k] at hlo hhi
    have hle1 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk'
    have hH : hM 1 (2 / k) = 2 * Real.sqrt (2 / k) - 2 / k := by
      rw [hM_of_le (by positivity) hle1, one_mul]
    rw [hH] at hlo hhi
    have lo : 2 * Real.sqrt (2 / k) - 4 / k ≤ gridFrontier k (1 / k) (1 / k) := by
      refine le_trans ?_ ((le_max_right _ _).trans hlo); ring_nf; rfl
    have hi : gridFrontier k (1 / k) (1 / k) ≤ 2 * Real.sqrt (2 / k) := by
      refine hhi.trans ((min_le_right _ _).trans (le_of_eq ?_)); ring
    have hs := mul_sqrt_two_div k hkpos
    refine ⟨lo, hi, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity), ← hs]
      have : ((k : ℝ) * Real.sqrt (2 / k) - 2) * (2 / k) = 2 * Real.sqrt (2 / k) - 4 / k := by
        field_simp; ring
      rw [this]; exact lo
    · rw [div_le_iff₀ (by positivity), ← hs]
      have : (k : ℝ) * Real.sqrt (2 / k) * (2 / k) = 2 * Real.sqrt (2 / k) := by field_simp
      rw [this]; exact hi
  refine ⟨per, ?_⟩
  rintro ⟨C, hC⟩
  set k : ℕ := ⌈(C + 2) ^ 2⌉₊ + 2 with hkdef
  have hk : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 := (per k hk).2.2.1
  have h2 : gridFrontier k (1 / k) (1 / k) / (2 / k) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    have := hC k hk
    have e : C * (1 / (k : ℝ) + 1 / k) = C * (2 / k) := by ring
    linarith
  have h3 : C + 2 < Real.sqrt (2 * k) := by
    rcases lt_or_ge (C + 2) 0 with h | h
    · exact lt_of_lt_of_le h (Real.sqrt_nonneg _)
    · rw [Real.lt_sqrt h]
      have : (C + 2) ^ 2 ≤ (⌈(C + 2) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have : (k : ℝ) = (⌈(C + 2) ^ 2⌉₊ : ℝ) + 2 := by rw [hkdef]; push_cast; ring
      nlinarith
  linarith

end Chemla2026
namespace Chemla2026
open Finset

/-- **Theorem 2.2(R)** (rates on the grid, two bidders of value `M = Jη`, `J ≥ 2`):
`(h_M(2ε) + 2η)/3 ≤ F_η(ε)`, `min{M, √(Mε)} ≤ h_M(2ε) ≤ 2√(2Mε)`, hence
`min{M, η + √(Mε)}/3 ≤ F_η(ε) ≤ 2√2 · min{M, η + √(Mε)}`, and `F_η(ε) = M` for `ε ≥ M/2`. -/
theorem rates (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    (hM (J * η) (2 * ε) + 2 * η) / 3 ≤ gridFrontier J η ε ∧
    min ((J : ℝ) * η) (Real.sqrt (J * η * ε)) ≤ hM (J * η) (2 * ε) ∧
    hM (J * η) (2 * ε) ≤ 2 * Real.sqrt (2 * (J * η) * ε) ∧
    min ((J : ℝ) * η) (η + Real.sqrt (J * η * ε)) / 3 ≤ gridFrontier J η ε ∧
    gridFrontier J η ε ≤ 2 * Real.sqrt 2 * min ((J : ℝ) * η) (η + Real.sqrt (J * η * ε)) ∧
    ((J : ℝ) * η / 2 ≤ ε → gridFrontier J η ε = J * η) := by
  set M := (J : ℝ) * η with hMdef
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM0 : 0 < M := by positivity
  obtain ⟨hlo, hhi, -⟩ := grid_frontier_bounds J hJ η hη ε hε
  rw [← hMdef] at hlo hhi
  have hF2 : 2 * η ≤ gridFrontier J η ε := (le_max_left _ _).trans hlo
  have hF3 : hM M (2 * ε) - 2 * η ≤ gridFrontier J η ε := (le_max_right _ _).trans hlo
  have hup : hM M (2 * ε) ≤ 2 * Real.sqrt (2 * M * ε) := by
    have := hM_le_two_sqrt (M := M) (u := 2 * ε) hM0.le (by linarith)
    rwa [show M * (2 * ε) = 2 * M * ε by ring] at this
  have hlow : min M (Real.sqrt (M * ε)) ≤ hM M (2 * ε) := by
    rcases le_total M (2 * ε) with h | h
    · rw [hM_of_ge hM0.le h]; exact min_le_left _ _
    · rw [hM_of_le (by linarith) h]
      have h1 : 2 * ε ≤ Real.sqrt (M * (2 * ε)) := Real.le_sqrt_of_sq_le (by nlinarith)
      have h2 : Real.sqrt (M * ε) ≤ Real.sqrt (M * (2 * ε)) := Real.sqrt_le_sqrt (by nlinarith)
      exact (min_le_right _ _).trans (by linarith)
  have hsq2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsplit : Real.sqrt (2 * M * ε) = Real.sqrt 2 * Real.sqrt (M * ε) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have hs0 : 0 ≤ Real.sqrt (M * ε) := Real.sqrt_nonneg _
  refine ⟨by linarith, hlow, hup, ?_, ?_, ?_⟩
  · have : min M (η + Real.sqrt (M * ε)) ≤ min M (Real.sqrt (M * ε)) + η := by
      rcases le_total M (Real.sqrt (M * ε)) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    linarith
  · refine hhi.trans ?_
    have hX : hM M (2 * ε) + 2 * η ≤ 2 * Real.sqrt 2 * (η + Real.sqrt (M * ε)) := by
      rw [hsplit] at hup; nlinarith
    rcases le_total M (η + Real.sqrt (M * ε)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hX
  · intro hbig
    refine le_antisymm (hhi.trans (min_le_left _ _)) ?_
    obtain ⟨hd, h0, h1, hD⟩ := zero_bids (J := J) η hη
    have hmem : shortfall η (fun b : Profile (fun _ : Fin 2 => J) =>
        (fun x : Fin (J + 1) => if x = 0 then (1 : ℝ) else 0) (b 0) *
        (fun x : Fin (J + 1) => if x = 0 then (1 : ℝ) else 0) (b 1)) J ∈
        {D : ℝ | ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧ swapGap η μ 0 ≤ ε ∧
          swapGap η μ 1 ≤ ε ∧ D = shortfall η μ J} :=
      ⟨_, hd, h0.trans (by linarith), h1.trans (by linarith), rfl⟩
    have hbdd : BddAbove {D : ℝ | ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧
        swapGap η μ 0 ≤ ε ∧ swapGap η μ 1 ≤ ε ∧ D = shortfall η μ J} := by
      refine ⟨M, ?_⟩
      rintro D ⟨μ, hμ, -, -, rfl⟩
      exact shortfall_le η hη.le μ hμ J
    have := le_csSup hbdd hmem
    rw [hD] at this; exact this

end Chemla2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open Chemla2026 in
theorem solution (J : ℕ) (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun y => lawC J m (y + 1) - lawC J m y
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    2 * cutoff η m - cutoff η m ^ 2 / (J * η) ≤
      shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by
  apply Chemla2026.construction_arch <;> assumption
