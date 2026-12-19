-- Prove2me | solution 1 for ProperEqExtensive.Def27.fixpa_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:16:16.512103+00:00
-- url     : https://prove2.me/submissions/2aa0ee9c-e7c8-4854-abbd-c5d47ae4b8b7

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point
import Theorems.hex_2a.hex_3a.Thm_ProperEqExtensive_Sec22_circuit_continuous

namespace ProperEqExtensive.Def27

open ProperEqExtensive

lemma cube_eq (n : ℕ) : cube n = Set.Icc (0 : Fin n → ℝ) 1 := by
  ext x; simp [cube, Set.mem_Icc, Pi.le_def, forall_and]

lemma rat_near (n : ℕ) (xs : Fin n → ℝ) (hxs : xs ∈ cube n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, (fun k => (q k : ℝ)) ∈ cube n ∧ eucDist (fun k => (q k : ℝ)) xs ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((n + 1) / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNδ : (n : ℝ) + 1 < N * δ := by rwa [div_lt_iff₀ hδ] at hN
  refine ⟨fun k => (⌊xs k * N⌋ : ℚ) / N, fun k => ?_, ?_⟩
  · have h0 := (hxs k).1; have h1 := (hxs k).2
    push_cast
    constructor
    · apply div_nonneg _ hNpos.le
      exact_mod_cast Int.floor_nonneg.2 (mul_nonneg h0 hNpos.le)
    · rw [div_le_one hNpos]
      calc (⌊xs k * N⌋ : ℝ) ≤ xs k * N := Int.floor_le _
        _ ≤ 1 * N := by gcongr
        _ = N := one_mul _
  · have hk : ∀ k, ((((⌊xs k * N⌋ : ℚ) / N : ℚ) : ℝ) - xs k) ^ 2 ≤ (1 / N) ^ 2 := by
      intro k
      push_cast
      have a1 := Int.floor_le (xs k * N)
      have a2 := Int.lt_floor_add_one (xs k * N)
      have e : (⌊xs k * N⌋ : ℝ) / N - xs k = ((⌊xs k * N⌋ : ℝ) - xs k * N) / N := by
        field_simp
      rw [e]
      apply sq_le_sq'
      · rw [le_div_iff₀ hNpos, neg_mul, one_div, inv_mul_cancel₀ hNpos.ne']; linarith
      · rw [div_le_div_iff_of_pos_right hNpos]; linarith
    unfold eucDist
    rw [show δ = Real.sqrt (δ ^ 2) from (Real.sqrt_sq hδ.le).symm]
    apply Real.sqrt_le_sqrt
    calc ∑ k, ((((⌊xs k * N⌋ : ℚ) / N : ℚ) : ℝ) - xs k) ^ 2 ≤ ∑ _k : Fin n, (1 / (N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k _ => hk k
      _ = n / N ^ 2 := by simp [div_pow]; ring
      _ ≤ δ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  
theorem fixpa_total' : fixpaProblem.Total := by
  intro c
  by_cases hc : ∃ (C : Circuit) (n : ℕ) (δ : ℚ), C.HasShape n n ∧ C.MapsCube n n ∧ 0 < δ ∧
      c = encNat n ++ encCircuit C ++ encRat δ
  · obtain ⟨C, n, δ, hS, hM, hδ, rfl⟩ := hc
    obtain ⟨xs, hxs, hfix⟩ := AGT.brouwer_fixed_point (E := Fin n → ℝ) (K := cube n)
      (by rw [cube_eq]; exact convex_Icc _ _) (by rw [cube_eq]; exact isCompact_Icc)
      ⟨0, fun k => by simp⟩ (C.toFun n) (Sec22.circuit_continuous C n n).continuousOn
      (fun x hx => hM x hx)
    obtain ⟨q, hq, hd⟩ := rat_near n xs hxs δ (by exact_mod_cast hδ)
    exact ⟨encRatVec q, Or.inr ⟨C, n, δ, hS, hM, hδ, rfl, q, rfl, hq, xs, hxs, hfix, hd⟩⟩
  · exact ⟨[], Or.inl hc⟩

end ProperEqExtensive.Def27

open ProperEqExtensive in
theorem solution : fixpaProblem.Total := ProperEqExtensive.Def27.fixpa_total'
