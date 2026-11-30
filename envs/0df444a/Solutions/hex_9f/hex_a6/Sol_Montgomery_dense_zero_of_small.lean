-- Prove2me | solution 1 for Montgomery.dense_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:48:48.43679+00:00
-- url     : https://prove2.me/submissions/55fd19c3-107c-4047-b5a0-d339769cc51d

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3)))
    (hr : 1 ≤ r) (hsmall : n < 10 ^ 6 * r ^ 3) : Dense G part n 0 where
  partite := hD.partite
  card_part := hD.card_part
  δ_nonneg := le_rfl
  deg v j hj := by
    have h := hD.deg v j hj
    have hpos : (0 : ℝ) < 10 ^ 6 * (r : ℝ) ^ 3 :=
      mul_pos (by norm_num) (pow_pos (by exact_mod_cast hr) 3)
    have hlt : (n : ℝ) - 1 < #(nbrIn G part v j) := by
      have h1 : (n : ℝ) < 10 ^ 6 * (r : ℝ) ^ 3 := by exact_mod_cast hsmall
      have h2 : (n : ℝ) / (10 ^ 6 * (r : ℝ) ^ 3) < 1 := (div_lt_one hpos).2 h1
      calc (n : ℝ) - 1 < n - n / (10 ^ 6 * (r : ℝ) ^ 3) := by linarith
        _ = (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n := by ring
        _ ≤ _ := h
    have : n ≤ #(nbrIn G part v j) := by
      by_contra hc
      push Not at hc
      have h3 : ((#(nbrIn G part v j) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hc
      push_cast at h3
      linarith
    simp only [sub_zero, one_mul]
    exact_mod_cast this
end Montgomery
