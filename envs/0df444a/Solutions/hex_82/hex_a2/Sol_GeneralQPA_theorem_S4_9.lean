-- Prove2me | solution 1 for GeneralQPA.theorem_S4_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:50:50.308708+00:00
-- url     : https://prove2.me/submissions/0b4afb10-d41f-48d0-9918-21e2035e5ebf

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace P2M_82a27070

lemma poly_growth (s : ℝ) (hs : 1 < s) (m : ℕ) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ x : ℕ, (1 + (x : ℝ)) ^ m ≤ K1 * s ^ x := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt m hs
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m / s ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr h
  obtain ⟨C, hC⟩ := h2.bddAbove_range
  have hs0 : 0 < s := by linarith
  refine ⟨max C 1 * s, by positivity, fun x => ?_⟩
  have hx : ((x + 1 : ℕ) : ℝ) ^ m / s ^ (x + 1) ≤ C := hC ⟨x, rfl⟩
  have hspos : 0 < s ^ (x + 1) := by positivity
  rw [div_le_iff₀ hspos] at hx
  have hc : ((x + 1 : ℕ) : ℝ) = 1 + (x : ℝ) := by push_cast; ring
  rw [hc] at hx
  calc (1 + (x : ℝ)) ^ m ≤ C * s ^ (x + 1) := hx
    _ ≤ max C 1 * s ^ (x + 1) := by gcongr; exact le_max_left _ _
    _ = max C 1 * s * s ^ x := by rw [pow_succ]; ring

lemma telescope {α : Type*} [DecidableEq α] (S : Finset α) (u v : α → ℝ) (U E : ℝ)
    (hU : 1 ≤ U) (hE : 0 ≤ E)
    (hu : ∀ i ∈ S, |u i| ≤ U) (hv : ∀ i ∈ S, |v i| ≤ U) (huv : ∀ i ∈ S, |u i - v i| ≤ E) :
    |∏ i ∈ S, u i - ∏ i ∈ S, v i| ≤ S.card * U ^ S.card * E := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have ih' := ih (fun i hi => hu i (mem_insert_of_mem hi)) (fun i hi => hv i (mem_insert_of_mem hi))
      (fun i hi => huv i (mem_insert_of_mem hi))
    have hua := hu a (mem_insert_self a S)
    have huva := huv a (mem_insert_self a S)
    have hU0 : 0 ≤ U := by linarith
    have hvS : |∏ i ∈ S, v i| ≤ U ^ S.card := by
      rw [abs_prod]
      calc ∏ i ∈ S, |v i| ≤ ∏ _i ∈ S, U :=
            prod_le_prod (fun i _ => abs_nonneg _) (fun i hi => hv i (mem_insert_of_mem hi))
        _ = U ^ S.card := prod_const _
    have key : u a * ∏ i ∈ S, u i - v a * ∏ i ∈ S, v i =
        u a * (∏ i ∈ S, u i - ∏ i ∈ S, v i) + (u a - v a) * ∏ i ∈ S, v i := by ring
    rw [key]
    have hpow : U ^ S.card ≤ U ^ (S.card + 1) := pow_le_pow_right₀ hU (Nat.le_succ _)
    calc |u a * (∏ i ∈ S, u i - ∏ i ∈ S, v i) + (u a - v a) * ∏ i ∈ S, v i|
        ≤ |u a| * |∏ i ∈ S, u i - ∏ i ∈ S, v i| + |u a - v a| * |∏ i ∈ S, v i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ U * (S.card * U ^ S.card * E) + E * U ^ S.card := by
          apply add_le_add
          · exact mul_le_mul hua ih' (abs_nonneg _) hU0
          · exact mul_le_mul huva hvS (abs_nonneg _) hE
      _ = (S.card : ℝ) * U ^ (S.card + 1) * E + U ^ S.card * E := by ring
      _ ≤ (S.card : ℝ) * U ^ (S.card + 1) * E + U ^ (S.card + 1) * E := by
          have := mul_le_mul_of_nonneg_right hpow hE
          linarith
      _ = ((S.card + 1 : ℕ) : ℝ) * U ^ (S.card + 1) * E := by push_cast; ring

lemma geom_identity (D c : ℝ) (hD : D ≠ 0) (hDc : D + c ≠ 0) (ι : ℕ) :
    1 / (D + c) - ∑ r ∈ range ι, (-c) ^ r / D ^ (r + 1) = (-c) ^ ι / (D ^ ι * (D + c)) := by
  induction ι with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub, ih]
    field_simp
    ring

lemma regroup {η : ℕ} (ι : ℕ) (g : (Fin η → ℕ) → ℝ) :
    ∑ j ∈ range (ι + 1), ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
        (fun rr => ∑ i, rr i = j), g rr =
      ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter (fun rr => ∑ i, rr i ≤ ι),
        g rr := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun rr : Fin η → ℕ => ∑ i, rr i)
    (t := range (ι + 1))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    apply sum_congr _ (fun _ _ => rfl)
    ext rr
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i => by have := h1 i; omega, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i => ?_, h3⟩
      have : rr i ≤ ∑ k, rr k := Finset.single_le_sum (fun k _ => Nat.zero_le (rr k)) (mem_univ i)
      omega
  · intro rr hrr
    simp only [mem_filter] at hrr
    rw [mem_range]; omega

lemma abstract_est {η : ℕ} (ι : ℕ) (Qf : Fin η → ℕ → ℝ) (a : Fin η → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (U V E : ℝ) (hU : 1 ≤ U) (hV : 0 ≤ V) (hE : 0 ≤ E) (hVU : ((ι : ℝ) + 1) * V ≤ U)
    (hQb : ∀ i r, r ≤ ι → |Qf i r| ≤ V)
    (ha : ∀ i, |1 + a i| ≤ U)
    (herr : ∀ i, |1 + a i - ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r| ≤ E) :
    |∏ i, (1 + a i) - ∑ j ∈ range (ι + 1),
        (∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
          (fun rr => ∑ i, rr i = j), ∏ i, Qf i (rr i)) / (n : ℝ) ^ j| ≤
      (η : ℝ) * U ^ η * E + ((ι : ℝ) + 1) ^ η * V ^ η / (n : ℝ) ^ (ι + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpoly_bd : ∀ i, |∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r| ≤ U := by
    intro i
    calc |∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r|
        ≤ ∑ r ∈ range (ι + 1), |Qf i r / (n : ℝ) ^ r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range (ι + 1), V := by
          apply sum_le_sum
          intro r hr
          rw [mem_range] at hr
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ r)]
          exact le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ hn1)) (hQb i r (by omega))
      _ = ((ι : ℝ) + 1) * V := by simp
      _ ≤ U := hVU
  have h3 : |∏ i, (1 + a i) - ∏ i, ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r| ≤
      (η : ℝ) * U ^ η * E := by
    have := telescope (univ : Finset (Fin η)) (fun i => 1 + a i)
      (fun i => ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r) U E hU hE (fun i _ => ha i)
      (fun i _ => hpoly_bd i) (fun i _ => herr i)
    simpa using this
  have hprod_poly : ∏ i, ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r =
      ∑ rr ∈ Fintype.piFinset (fun _ : Fin η => range (ι + 1)),
        ∏ i, (Qf i (rr i) / (n : ℝ) ^ (rr i)) :=
    prod_univ_sum _ _
  have hsum_eq : ∑ j ∈ range (ι + 1),
      (∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
        (fun rr => ∑ i, rr i = j), ∏ i, Qf i (rr i)) / (n : ℝ) ^ j =
      ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter (fun rr => ∑ i, rr i ≤ ι),
        ∏ i, (Qf i (rr i) / (n : ℝ) ^ (rr i)) := by
    rw [← regroup]
    apply sum_congr rfl
    intro j _
    rw [sum_div]
    apply sum_congr rfl
    intro rr hrr
    rw [mem_filter] at hrr
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hrr.2]
  have hdiff : ∏ i, ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r - ∑ j ∈ range (ι + 1),
      (∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
        (fun rr => ∑ i, rr i = j), ∏ i, Qf i (rr i)) / (n : ℝ) ^ j =
      ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
        (fun rr => ¬ (∑ i, rr i ≤ ι)), ∏ i, (Qf i (rr i) / (n : ℝ) ^ (rr i)) := by
    rw [hprod_poly, hsum_eq, ← sum_filter_add_sum_filter_not
      (Fintype.piFinset fun _ : Fin η => range (ι + 1)) (fun rr => ∑ i, rr i ≤ ι)]
    ring
  have h5 : |∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
        (fun rr => ¬ (∑ i, rr i ≤ ι)), ∏ i, (Qf i (rr i) / (n : ℝ) ^ (rr i))| ≤
      ((ι : ℝ) + 1) ^ η * V ^ η / (n : ℝ) ^ (ι + 1) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hVη : 0 ≤ V ^ η := pow_nonneg hV _
    calc ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
          (fun rr => ¬ (∑ i, rr i ≤ ι)), |∏ i, (Qf i (rr i) / (n : ℝ) ^ (rr i))|
        ≤ ∑ _rr ∈ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
          (fun rr => ¬ (∑ i, rr i ≤ ι)), V ^ η / (n : ℝ) ^ (ι + 1) := by
          apply sum_le_sum
          intro rr hrr
          rw [mem_filter, Fintype.mem_piFinset] at hrr
          have hrr1 : ∀ i, rr i ≤ ι := fun i => by have := hrr.1 i; rw [mem_range] at this; omega
          have hrr2 : ι + 1 ≤ ∑ i, rr i := by have := hrr.2; omega
          rw [prod_div_distrib, prod_pow_eq_pow_sum, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (∑ i, rr i))]
          have hprod : |∏ i, Qf i (rr i)| ≤ V ^ η := by
            rw [abs_prod]
            calc ∏ i, |Qf i (rr i)| ≤ ∏ _i : Fin η, V :=
                  prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hQb i (rr i) (hrr1 i))
              _ = V ^ η := by simp
          calc |∏ i, Qf i (rr i)| / (n : ℝ) ^ (∑ i, rr i) ≤ V ^ η / (n : ℝ) ^ (∑ i, rr i) :=
                div_le_div_of_nonneg_right hprod (by positivity)
            _ ≤ V ^ η / (n : ℝ) ^ (ι + 1) :=
                div_le_div_of_nonneg_left hVη (by positivity) (pow_le_pow_right₀ hn1 hrr2)
      _ = (((Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
          (fun rr => ¬ (∑ i, rr i ≤ ι))).card : ℝ) * (V ^ η / (n : ℝ) ^ (ι + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((ι : ℝ) + 1) ^ η * (V ^ η / (n : ℝ) ^ (ι + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : ((Fintype.piFinset fun _ : Fin η => range (ι + 1)).filter
              (fun rr => ¬ (∑ i, rr i ≤ ι))).card ≤ (ι + 1) ^ η := by
            calc _ ≤ (Fintype.piFinset fun _ : Fin η => range (ι + 1)).card := card_filter_le _ _
              _ = (ι + 1) ^ η := by simp [Fintype.card_piFinset]
          exact_mod_cast this
      _ = ((ι : ℝ) + 1) ^ η * V ^ η / (n : ℝ) ^ (ι + 1) := by ring
  have hsplit : ∏ i, (1 + a i) - ∑ j ∈ range (ι + 1),
        (∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
          (fun rr => ∑ i, rr i = j), ∏ i, Qf i (rr i)) / (n : ℝ) ^ j =
      (∏ i, (1 + a i) - ∏ i, ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r) +
      (∏ i, ∑ r ∈ range (ι + 1), Qf i r / (n : ℝ) ^ r - ∑ j ∈ range (ι + 1),
        (∑ rr ∈ (Fintype.piFinset fun _ : Fin η => range (j + 1)).filter
          (fun rr => ∑ i, rr i = j), ∏ i, Qf i (rr i)) / (n : ℝ) ^ j) := by ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  rw [hdiff]
  exact add_le_add h3 h5

end P2M_82a27070

open P2M_82a27070 in
theorem solution {d : ℕ} (s : ℝ) (hs : 1 < s) (qdeg ι η : ℕ) (ϵ : ℝ) (hϵ : 0 < ϵ)
    (σ : Fin η → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (Cc : ℝ)
    (P : Fin η → (Edge d → ℕ) → ℝ) (CP : ℝ)
    (hP : ∀ i t, |P i t| ≤ CP * (1 + (tNorm t : ℝ)) ^ qdeg) :
    let Q : (Fin η → ℝ) → (Fin η → ℝ) → Fin η → ℕ → (Edge d → ℕ) → ℝ :=
      fun Δbar c i r t => if r = 0 then 1 else σ i * (-c i) ^ (r - 1) / Δbar i ^ r * P i t
    let coeff : (Fin η → ℝ) → (Fin η → ℝ) → ℕ → (Edge d → ℕ) → ℝ :=
      fun Δbar c j t => ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
        (fun rr => ∑ i, rr i = j), ∏ i, Q Δbar c i (rr i) t
    (∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) →
      (∀ i, ∃ z : ℕ, (z : ℝ) = n * Δbar i) → (∀ i, |c i| ≤ Cc) → ∀ t,
        |∏ i, (1 + σ i * P i t / (n * Δbar i + c i)) -
            ∑ j ∈ Finset.range (ι + 1), coeff Δbar c j t / (n : ℝ) ^ j| ≤
          K * s ^ tNorm t / (n : ℝ) ^ (ι + 1)) ∧
    (∀ Δbar c t, coeff Δbar c 0 t = 1) ∧
    (∀ Δbar c t, coeff Δbar c 1 t = ∑ i, σ i * P i t / Δbar i) ∧
    (∃ K : ℝ, ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) → (∀ i, |c i| ≤ Cc) →
      ∀ j ≤ ι, ∀ t, |coeff Δbar c j t| ≤ K * s ^ tNorm t) := by
  intro Q coeff
  have hσ1 : ∀ i, |σ i| = 1 := by intro i; rcases hσ i with h | h <;> simp [h]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (|Cc| + 1) ^ ι * (1 / ϵ + 1) ^ (ι + 1) * (|CP| + 1) := ⟨_, rfl⟩
  have hϵinv : 0 < 1 / ϵ := by positivity
  have hpow1 : 1 ≤ (|Cc| + 1) ^ ι := one_le_pow₀ (by linarith [abs_nonneg Cc])
  have hpow2 : 1 / ϵ + 1 ≤ (1 / ϵ + 1) ^ (ι + 1) := le_self_pow₀ (by linarith) (by omega)
  have hA2 : |CP| / ϵ + 1 ≤ A := by
    have h1 : |CP| / ϵ + 1 ≤ (1 / ϵ + 1) * (|CP| + 1) := by
      have : (1 / ϵ + 1) * (|CP| + 1) = |CP| / ϵ + 1 / ϵ + |CP| + 1 := by ring
      rw [this]; have := abs_nonneg CP; linarith
    have h2 : (1 / ϵ + 1) * (|CP| + 1) ≤ A := by
      rw [hA]
      calc (1 / ϵ + 1) * (|CP| + 1) = 1 * (1 / ϵ + 1) * (|CP| + 1) := by ring
        _ ≤ (|Cc| + 1) ^ ι * (1 / ϵ + 1) ^ (ι + 1) * (|CP| + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    linarith
  have hA1 : 1 ≤ A := by
    have : 0 ≤ |CP| / ϵ := by positivity
    linarith
  have hA0 : 0 ≤ A := by linarith
  have hQ : ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) → (∀ i, |c i| ≤ Cc) → ∀ i r t, r ≤ ι →
      |Q Δbar c i r t| ≤ A * (1 + (tNorm t : ℝ)) ^ qdeg := by
    intro Δbar c hΔ hc i r t hr
    have hX1 : (1 : ℝ) ≤ (1 + (tNorm t : ℝ)) ^ qdeg :=
      one_le_pow₀ (by have := (tNorm t).cast_nonneg (α := ℝ); linarith)
    by_cases hr0 : r = 0
    · simp only [Q, if_pos hr0, abs_one]
      nlinarith
    · simp only [Q, if_neg hr0]
      have hΔpos : 0 < Δbar i := lt_of_lt_of_le hϵ (hΔ i)
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, hσ1, one_mul, abs_of_pos hΔpos]
      have h1 : |c i| ^ (r - 1) ≤ (|Cc| + 1) ^ ι := by
        calc |c i| ^ (r - 1) ≤ (|Cc| + 1) ^ (r - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (by linarith [hc i, le_abs_self Cc]) _
          _ ≤ (|Cc| + 1) ^ ι := pow_le_pow_right₀ (by linarith [abs_nonneg Cc]) (by omega)
      have h2 : (1 / Δbar i) ^ r ≤ (1 / ϵ + 1) ^ (ι + 1) := by
        have : 1 / Δbar i ≤ 1 / ϵ := one_div_le_one_div_of_le hϵ (hΔ i)
        calc (1 / Δbar i) ^ r ≤ (1 / ϵ + 1) ^ r :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ (1 / ϵ + 1) ^ (ι + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : |P i t| ≤ (|CP| + 1) * (1 + (tNorm t : ℝ)) ^ qdeg := by
        calc |P i t| ≤ CP * (1 + (tNorm t : ℝ)) ^ qdeg := hP i t
          _ ≤ (|CP| + 1) * (1 + (tNorm t : ℝ)) ^ qdeg := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [le_abs_self CP]
      calc |c i| ^ (r - 1) / Δbar i ^ r * |P i t|
          = |c i| ^ (r - 1) * (1 / Δbar i) ^ r * |P i t| := by
            rw [one_div_pow]; ring
        _ ≤ (|Cc| + 1) ^ ι * (1 / ϵ + 1) ^ (ι + 1) *
              ((|CP| + 1) * (1 + (tNorm t : ℝ)) ^ qdeg) := by
            apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
              (abs_nonneg _) (by positivity)
        _ = A * (1 + (tNorm t : ℝ)) ^ qdeg := by rw [hA]; ring
  have hprodQ : ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) → (∀ i, |c i| ≤ Cc) →
      ∀ (rr : Fin η → ℕ), (∀ i, rr i ≤ ι) → ∀ t,
      |∏ i, Q Δbar c i (rr i) t| ≤ (A * (1 + (tNorm t : ℝ)) ^ qdeg) ^ η := by
    intro Δbar c hΔ hc rr hrr t
    rw [abs_prod]
    calc ∏ i, |Q Δbar c i (rr i) t| ≤ ∏ _i : Fin η, (A * (1 + (tNorm t : ℝ)) ^ qdeg) :=
          prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hQ Δbar c hΔ hc i (rr i) t (hrr i))
      _ = (A * (1 + (tNorm t : ℝ)) ^ qdeg) ^ η := by simp
  obtain ⟨K1, hK1pos, hK1⟩ := poly_growth s hs (qdeg * (η + 1))
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = 2 * |CP| * |Cc| ^ ι / ϵ ^ (ι + 1) := ⟨_, rfl⟩
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  refine ⟨⟨((η : ℝ) * ((ι + 2) * A) ^ η * B1 + (ι + 1) ^ η * A ^ η) * K1,
    ⌈2 * |Cc| / ϵ⌉₊ + 1, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn Δbar c hΔ _hz hc t
    have hn1' : 1 ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
    have hn0 : (0 : ℝ) < n := by linarith
    have hnne : (n : ℝ) ≠ 0 := hn0.ne'
    have hϵne : ϵ ≠ 0 := hϵ.ne'
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + (tNorm t : ℝ) := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by rw [hX]; have := (tNorm t).cast_nonneg (α := ℝ); linarith
    have hXq : 1 ≤ X ^ qdeg := one_le_pow₀ hX1
    have hXq0 : 0 ≤ X ^ qdeg := by linarith
    have hAX1 : 1 ≤ A * X ^ qdeg := by nlinarith
    have hP' : ∀ i, |P i t| ≤ |CP| * X ^ qdeg := fun i => by
      rw [hX]
      exact le_trans (hP i t) (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hQ' : ∀ i r, r ≤ ι → |Q Δbar c i r t| ≤ A * X ^ qdeg := fun i r hr => by
      rw [hX]; exact hQ Δbar c hΔ hc i r t hr
    have hD : ∀ i, (n : ℝ) * ϵ ≤ n * Δbar i := fun i => mul_le_mul_of_nonneg_left (hΔ i) hn0.le
    have hDc : ∀ i, (n : ℝ) * ϵ / 2 ≤ n * Δbar i + c i := by
      intro i
      have hnϵ : 2 * |Cc| < n * ϵ := by
        have h1 : 2 * |Cc| / ϵ ≤ ⌈2 * |Cc| / ϵ⌉₊ := Nat.le_ceil _
        have h2 : ((⌈2 * |Cc| / ϵ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at h2
        have h3 : 2 * |Cc| / ϵ < n := by linarith
        rwa [div_lt_iff₀ hϵ] at h3
      have h1 := hD i
      have h2 := neg_abs_le (c i)
      have h3 := hc i
      have h4 := le_abs_self Cc
      linarith
    have hnϵ0 : 0 < (n : ℝ) * ϵ := by positivity
    have herr : ∀ i, |1 + σ i * P i t / (n * Δbar i + c i) -
        ∑ r ∈ range (ι + 1), Q Δbar c i r t / (n : ℝ) ^ r| ≤ B1 * X ^ qdeg / (n : ℝ) ^ (ι + 1) := by
      intro i
      have hΔpos : 0 < Δbar i := lt_of_lt_of_le hϵ (hΔ i)
      have hDpos : 0 < (n : ℝ) * Δbar i := by positivity
      have hDcpos : 0 < (n : ℝ) * Δbar i + c i := by have := hDc i; linarith
      have hQ0 : Q Δbar c i 0 t = 1 := by simp [Q]
      have hQs : ∀ r, Q Δbar c i (r + 1) t = σ i * (-c i) ^ r / Δbar i ^ (r + 1) * P i t := by
        intro r; simp [Q]
      have hpoly_eq : ∑ r ∈ range (ι + 1), Q Δbar c i r t / (n : ℝ) ^ r =
          1 + σ i * P i t * ∑ r ∈ range ι, (-c i) ^ r / ((n : ℝ) * Δbar i) ^ (r + 1) := by
        rw [sum_range_succ', hQ0, pow_zero, div_one, add_comm, mul_sum]
        congr 1
        apply sum_congr rfl
        intro r _
        rw [hQs, mul_pow]
        ring
      have he_eq : 1 + σ i * P i t / (n * Δbar i + c i) -
          ∑ r ∈ range (ι + 1), Q Δbar c i r t / (n : ℝ) ^ r =
          σ i * P i t * ((-c i) ^ ι / (((n : ℝ) * Δbar i) ^ ι * ((n : ℝ) * Δbar i + c i))) := by
        rw [hpoly_eq, ← geom_identity _ _ hDpos.ne' hDcpos.ne' ι]
        ring
      rw [he_eq, abs_mul, abs_mul, hσ1, one_mul, abs_div, abs_pow, abs_neg, abs_mul, abs_pow,
        abs_of_pos hDpos, abs_of_pos hDcpos]
      have hc' : |c i| ^ ι ≤ |Cc| ^ ι :=
        pow_le_pow_left₀ (abs_nonneg _) (le_trans (hc i) (le_abs_self _)) _
      have hden : ((n : ℝ) * ϵ) ^ ι * ((n : ℝ) * ϵ / 2) ≤
          ((n : ℝ) * Δbar i) ^ ι * ((n : ℝ) * Δbar i + c i) :=
        mul_le_mul (pow_le_pow_left₀ hnϵ0.le (hD i) _) (hDc i) (by positivity) (by positivity)
      have hden0 : 0 < ((n : ℝ) * ϵ) ^ ι * ((n : ℝ) * ϵ / 2) := by positivity
      calc |P i t| * (|c i| ^ ι / (((n : ℝ) * Δbar i) ^ ι * ((n : ℝ) * Δbar i + c i)))
          ≤ (|CP| * X ^ qdeg) * (|Cc| ^ ι / (((n : ℝ) * ϵ) ^ ι * ((n : ℝ) * ϵ / 2))) := by
            apply mul_le_mul (hP' i) _ (by positivity) (mul_nonneg (abs_nonneg _) hXq0)
            exact div_le_div₀ (by positivity) hc' hden0 hden
        _ = B1 * X ^ qdeg / (n : ℝ) ^ (ι + 1) := by
            rw [hB1]
            field_simp
            ring
    have ha_bd : ∀ i, |1 + σ i * P i t / (n * Δbar i + c i)| ≤ ((ι : ℝ) + 2) * (A * X ^ qdeg) := by
      intro i
      have hDc' : ϵ / 2 ≤ (n : ℝ) * Δbar i + c i := by
        have := hDc i
        have : ϵ / 2 ≤ (n : ℝ) * ϵ / 2 := by nlinarith
        linarith
      have hϵ2 : 0 < ϵ / 2 := by positivity
      have hDcpos : 0 < (n : ℝ) * Δbar i + c i := by linarith
      calc |1 + σ i * P i t / (n * Δbar i + c i)|
          ≤ |(1 : ℝ)| + |σ i * P i t / (n * Δbar i + c i)| := abs_add_le _ _
        _ = 1 + |P i t| / ((n : ℝ) * Δbar i + c i) := by
            rw [abs_one, abs_div, abs_mul, hσ1, one_mul, abs_of_pos hDcpos]
        _ ≤ 1 + (|CP| * X ^ qdeg) / (ϵ / 2) := by
            have := div_le_div₀ (mul_nonneg (abs_nonneg _) hXq0) (hP' i) hϵ2 hDc'
            linarith
        _ = 1 + 2 * (|CP| / ϵ) * X ^ qdeg := by field_simp
        _ ≤ 2 * A * X ^ qdeg := by
            have := mul_le_mul_of_nonneg_right hA2 hXq0
            nlinarith
        _ ≤ ((ι : ℝ) + 2) * (A * X ^ qdeg) := by
            have : (2 : ℝ) ≤ (ι : ℝ) + 2 := by have := (ι).cast_nonneg (α := ℝ); linarith
            nlinarith
    have hι0 : (0 : ℝ) ≤ ι := (ι).cast_nonneg
    have hmain := abstract_est ι (fun i r => Q Δbar c i r t)
      (fun i => σ i * P i t / (n * Δbar i + c i)) n hn1'
      (((ι : ℝ) + 2) * (A * X ^ qdeg)) (A * X ^ qdeg) (B1 * X ^ qdeg / (n : ℝ) ^ (ι + 1))
      (by nlinarith) (by linarith)
      (div_nonneg (mul_nonneg hB10 hXq0) (by positivity))
      (by nlinarith) hQ' ha_bd herr
    refine le_trans hmain ?_
    have hXpow : X ^ (qdeg * η) ≤ X ^ (qdeg * (η + 1)) :=
      pow_le_pow_right₀ hX1 (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hXK : X ^ (qdeg * (η + 1)) ≤ K1 * s ^ tNorm t := by rw [hX]; exact hK1 (tNorm t)
    have hc1 : 0 ≤ (η : ℝ) * (((ι : ℝ) + 2) * A) ^ η * B1 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by positivity) _)) hB10
    have hc2 : 0 ≤ ((ι : ℝ) + 1) ^ η * A ^ η := mul_nonneg (by positivity) (pow_nonneg hA0 _)
    have hnpow : 0 < (n : ℝ) ^ (ι + 1) := by positivity
    have e1 : (η : ℝ) * (((ι : ℝ) + 2) * (A * X ^ qdeg)) ^ η * (B1 * X ^ qdeg / (n : ℝ) ^ (ι + 1)) +
        ((ι : ℝ) + 1) ^ η * (A * X ^ qdeg) ^ η / (n : ℝ) ^ (ι + 1) =
        ((η : ℝ) * (((ι : ℝ) + 2) * A) ^ η * B1 * X ^ (qdeg * (η + 1)) +
          ((ι : ℝ) + 1) ^ η * A ^ η * X ^ (qdeg * η)) / (n : ℝ) ^ (ι + 1) := by
      rw [show X ^ (qdeg * (η + 1)) = (X ^ qdeg) ^ η * X ^ qdeg by rw [pow_mul, pow_succ],
        show X ^ (qdeg * η) = (X ^ qdeg) ^ η by rw [pow_mul], mul_pow, mul_pow, mul_pow]
      ring
    rw [e1]
    calc ((η : ℝ) * (((ι : ℝ) + 2) * A) ^ η * B1 * X ^ (qdeg * (η + 1)) +
          ((ι : ℝ) + 1) ^ η * A ^ η * X ^ (qdeg * η)) / (n : ℝ) ^ (ι + 1)
        ≤ (((η : ℝ) * (((ι : ℝ) + 2) * A) ^ η * B1 + ((ι : ℝ) + 1) ^ η * A ^ η) *
            X ^ (qdeg * (η + 1))) / (n : ℝ) ^ (ι + 1) := by
          apply div_le_div_of_nonneg_right _ hnpow.le
          nlinarith [mul_le_mul_of_nonneg_left hXpow hc2]
      _ ≤ (((η : ℝ) * (((ι : ℝ) + 2) * A) ^ η * B1 + ((ι : ℝ) + 1) ^ η * A ^ η) *
            (K1 * s ^ tNorm t)) / (n : ℝ) ^ (ι + 1) := by
          apply div_le_div_of_nonneg_right _ hnpow.le
          exact mul_le_mul_of_nonneg_left hXK (by linarith)
      _ = _ := by ring
  · intro Δbar c t
    show ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (0 + 1)).filter
      (fun rr => ∑ i, rr i = 0), ∏ i, Q Δbar c i (rr i) t = 1
    have hset : (Fintype.piFinset fun _ : Fin η => Finset.range (0 + 1)).filter
        (fun rr => ∑ i, rr i = 0) = {fun _ => 0} := by
      ext rr
      simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, _⟩; funext i; have := h1 i; omega
      · rintro rfl; simp
    rw [hset, sum_singleton]
    simp [Q]
  · intro Δbar c t
    show ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (1 + 1)).filter
      (fun rr => ∑ i, rr i = 1), ∏ i, Q Δbar c i (rr i) t = ∑ i, σ i * P i t / Δbar i
    have hset : (Fintype.piFinset fun _ : Fin η => Finset.range (1 + 1)).filter
        (fun rr => ∑ i, rr i = 1) =
        Finset.univ.image (fun i : Fin η => (Pi.single i 1 : Fin η → ℕ)) := by
      ext rr
      simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, -, hi⟩ :=
          Finset.exists_ne_zero_of_sum_ne_zero (by rw [h2]; exact one_ne_zero : ∑ k, rr k ≠ 0)
        refine ⟨i, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same]; have := h1 j; omega
        · have hsub : rr i + rr j ≤ ∑ k, rr k := by
            have := Finset.sum_le_sum_of_subset (f := rr) (Finset.subset_univ {i, j})
            rwa [Finset.sum_pair (Ne.symm hji)] at this
          simp only [Pi.single_apply, hji, if_false]
          omega
      · rintro ⟨i, rfl⟩
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp
          · simp only [Pi.single_apply, hji, if_false]; omega
        · simp
    rw [hset, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_eq_single i]
      · simp only [Q, Pi.single_eq_same, one_ne_zero, if_false, Nat.sub_self, pow_zero, pow_one]
        ring
      · intro j _ hj
        simp only [Q, Pi.single_apply, hj, if_false, if_true]
      · intro h; exact absurd (mem_univ i) h
    · intro i _ j _ hij
      by_contra hne
      have := congrFun hij i
      simp only [Pi.single_apply, if_true] at this
      rw [if_neg hne] at this
      exact one_ne_zero this
  · refine ⟨((ι : ℝ) + 1) ^ η * A ^ η * K1, ?_⟩
    intro Δbar c hΔ hc j hj t
    have hX1 : (1 : ℝ) ≤ 1 + (tNorm t : ℝ) := by
      have := (tNorm t).cast_nonneg (α := ℝ); linarith
    have hXq : (1 : ℝ) ≤ (1 + (tNorm t : ℝ)) ^ qdeg := one_le_pow₀ hX1
    have hAX0 : 0 ≤ A * (1 + (tNorm t : ℝ)) ^ qdeg := by nlinarith
    have hcard : (((Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
        (fun rr => ∑ i, rr i = j)).card : ℝ) ≤ ((ι : ℝ) + 1) ^ η := by
      have h1 : ((Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
          (fun rr => ∑ i, rr i = j)).card ≤ (j + 1) ^ η := by
        calc _ ≤ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).card :=
              card_filter_le _ _
          _ = (j + 1) ^ η := by simp [Fintype.card_piFinset]
      have h2 : (j + 1) ^ η ≤ (ι + 1) ^ η := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast le_trans h1 h2
    calc |coeff Δbar c j t|
        = |∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
            (fun rr => ∑ i, rr i = j), ∏ i, Q Δbar c i (rr i) t| := rfl
      _ ≤ ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
            (fun rr => ∑ i, rr i = j), |∏ i, Q Δbar c i (rr i) t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
            (fun rr => ∑ i, rr i = j), (A * (1 + (tNorm t : ℝ)) ^ qdeg) ^ η := by
          apply sum_le_sum
          intro rr hrr
          rw [mem_filter, Fintype.mem_piFinset] at hrr
          apply hprodQ Δbar c hΔ hc rr _ t
          intro i
          have := hrr.1 i
          rw [mem_range] at this
          omega
      _ = (((Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
            (fun rr => ∑ i, rr i = j)).card : ℝ) * (A * (1 + (tNorm t : ℝ)) ^ qdeg) ^ η := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((ι : ℝ) + 1) ^ η * (A * (1 + (tNorm t : ℝ)) ^ qdeg) ^ η :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg hAX0 _)
      _ = ((ι : ℝ) + 1) ^ η * A ^ η * (1 + (tNorm t : ℝ)) ^ (qdeg * η) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((ι : ℝ) + 1) ^ η * A ^ η * (1 + (tNorm t : ℝ)) ^ (qdeg * (η + 1)) := by
          apply mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hX1 (Nat.mul_le_mul_left _ (Nat.le_succ _)))
          exact mul_nonneg (by positivity) (pow_nonneg hA0 _)
      _ ≤ ((ι : ℝ) + 1) ^ η * A ^ η * (K1 * s ^ tNorm t) := by
          apply mul_le_mul_of_nonneg_left (hK1 (tNorm t))
          exact mul_nonneg (by positivity) (pow_nonneg hA0 _)
      _ = ((ι : ℝ) + 1) ^ η * A ^ η * K1 * s ^ tNorm t := by ring

