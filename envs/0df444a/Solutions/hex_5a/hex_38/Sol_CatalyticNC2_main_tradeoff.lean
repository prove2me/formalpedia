-- Prove2me | solution 1 for CatalyticNC2.main_tradeoff
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:08:58.765508+00:00
-- url     : https://prove2.me/submissions/e1eeaf24-6b8b-4bd0-969c-91b29dc327fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Theorems.hex_fd.hex_f7.Thm_CatalyticNC2_wide_compile
import Theorems.hex_dc.hex_73.Thm_CatalyticNC2_l1_width_tradeoff
import Theorems.hex_41.hex_2e.Thm_CatalyticNC2_l1_program_tradeoff
open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolTradeoff

theorem encode_length_ge (I : Instance) (h : I.Valid) : 5 ≤ I.encode.length := by
  obtain ⟨ho, _⟩ := h
  simp only [Instance.encode, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem input_length_ge (b : ℕ) (I : Instance) (h : I.Valid) :
    5 ≤ (unary b ++ I.encode).length := by
  have := encode_length_ge I h
  rw [List.length_append]
  omega

theorem logBudget_le (n : ℕ) (hn : 5 ≤ n) : logBudget n ≤ 2 * Nat.log 2 n := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 := Nat.log_mul_base (by norm_num) (by omega)
  have h3 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem logBudget_succ_le (n : ℕ) (hn : 5 ≤ n) : logBudget n + 1 ≤ n ^ 2 := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  nlinarith

theorem sum_le (n W t tw : ℕ) (hn : 5 ≤ n) (hW : 1 ≤ W) (ht : t ≤ W) (htw : tw ≤ W) :
    t + tw + n + 2 ≤ W * n ^ 2 := by
  have h1 : n + 4 ≤ n ^ 2 := by nlinarith
  have h2 : n ≤ W * n := Nat.le_mul_of_pos_left _ hW
  calc t + tw + n + 2 ≤ W * (n + 4) := by rw [Nat.mul_add]; omega
    _ ≤ W * n ^ 2 := Nat.mul_le_mul_left _ h1

theorem time_le (n A k₁ k₂ E ω t tw t' : ℕ) (hn : 5 ≤ n) (hω : ω = logBudget n + E)
    (ht : t ≤ n ^ k₂ * 2 ^ (k₂ * E)) (htw : tw ≤ n ^ k₁)
    (ht' : t' ≤ A * (ω + 1) ^ 2 * (t + tw + n + 2)) :
    t' ≤ n ^ (A + k₁ + k₂ + 6) * 2 ^ ((k₂ + 2) * E) := by
  have hA : A ≤ n ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ n ^ A := Nat.pow_le_pow_left (by omega) A
    omega
  have hlb := logBudget_succ_le n hn
  have hE : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have hω1 : ω + 1 ≤ n ^ 2 * 2 ^ E := by
    calc ω + 1 ≤ (logBudget n + 1) * (E + 1) := by subst hω; nlinarith
      _ ≤ n ^ 2 * 2 ^ E := Nat.mul_le_mul hlb hE
  have hX : 0 < n ^ k₁ := Nat.pow_pos (by omega)
  have hY : 0 < n ^ k₂ := Nat.pow_pos (by omega)
  have hZ : 0 < 2 ^ (k₂ * E) := Nat.pow_pos (by norm_num)
  have hYZ : 0 < n ^ k₂ * 2 ^ (k₂ * E) := Nat.mul_pos hY hZ
  have h3 : t + tw + n + 2 ≤ n ^ k₁ * (n ^ k₂ * 2 ^ (k₂ * E)) * n ^ 2 :=
    sum_le n _ t tw hn (Nat.mul_pos hX hYZ)
      (le_trans ht (Nat.le_mul_of_pos_left _ hX))
      (le_trans htw (Nat.le_mul_of_pos_right _ hYZ))
  calc t' ≤ A * (ω + 1) ^ 2 * (t + tw + n + 2) := ht'
    _ ≤ n ^ A * (n ^ 2 * 2 ^ E) ^ 2 * (n ^ k₁ * (n ^ k₂ * 2 ^ (k₂ * E)) * n ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hω1 2)) h3
    _ = n ^ (A + k₁ + k₂ + 6) * 2 ^ ((k₂ + 2) * E) := by ring

theorem space_le (n B C E ω : ℕ) (hn : 5 ≤ n) (hω : ω = logBudget n + E) (hC : 2 * B ≤ C) :
    B * ω ≤ C * (Nat.log 2 n + E) := by
  have h2 := logBudget_le n hn
  subst hω
  calc B * (logBudget n + E) ≤ B * (2 * (Nat.log 2 n + E)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * B * (Nat.log 2 n + E) := by ring
    _ ≤ C * (Nat.log 2 n + E) := Nat.mul_le_mul_right _ hC

end CatalyticNC2.SolTradeoff

open CatalyticNC2.SolTradeoff in
theorem solution :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool, τ.length = (L + 1) * n ^ c * 2 ^ (c * b) →
          Evaluates M x τ [I.value]
            (c * (Nat.log 2 n + b + L * Nat.log 2 (b + 2)))
            (n ^ c * 2 ^ (c * (b + L * Nat.log 2 (b + 2)))) := by
  obtain ⟨R₁, c₁, k₁, Wd, ρ, hR₁, hc₁, hW⟩ := l1_width_tradeoff
  obtain ⟨R₂, c₂, k₂, P, hR₂, hc₂, hP⟩ := l1_program_tradeoff
  obtain ⟨M, A, B, hM⟩ := wide_compile R₁ c₁ R₂ c₂ hR₁ hc₁ hR₂ hc₂ Wd ρ P
  refine ⟨M, A + k₁ + k₂ + 2 * B + 8, ?_⟩
  intro b I hI hb hbD
  dsimp only
  intro τ hτ
  have hn : 5 ≤ (unary b ++ I.encode).length := input_length_ge b I hI
  obtain ⟨sw, tw, hEw, hcatw, houtw, hω, htw⟩ := hW b I hI hb hbD τ
  have hτ' : ((I.depthBound + (b - 1)) / b + 1) * (unary b ++ I.encode).length ^ k₂ *
      2 ^ (k₂ * b) ≤ τ.length := by
    rw [hτ]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨s', t, hE, hcat, hout, ht⟩ := hP b I hI hb hbD τ hτ'
  rw [← hω] at hE
  have hω' : sw.reg ρ = logBudget (unary b ++ I.encode).length +
      (b + (I.depthBound + (b - 1)) / b * Nat.log 2 (b + 2)) := by
    rw [hω, Nat.add_assoc]
  have hlb : logBudget (unary b ++ I.encode).length ≤ sw.reg ρ := by
    rw [hω']; exact Nat.le_add_right _ _
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ :=
    hM (unary b ++ I.encode) τ sw tw s' t hEw hcatw houtw hlb hE
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · have h1 := time_le _ A k₁ k₂ _ _ t tw t' hn hω' ht htw ht'
    exact le_trans h1 (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))))
  · intro s hs cf hcf
    have h1 := hwb s hs cf hcf
    have h2 := space_le (unary b ++ I.encode).length B (A + k₁ + k₂ + 2 * B + 8) _ _ hn hω'
      (by omega)
    have h3 : Nat.log 2 (unary b ++ I.encode).length + b +
        (I.depthBound + (b - 1)) / b * Nat.log 2 (b + 2) =
        Nat.log 2 (unary b ++ I.encode).length +
        (b + (I.depthBound + (b - 1)) / b * Nat.log 2 (b + 2)) := Nat.add_assoc _ _ _
    rw [h3]
    omega
