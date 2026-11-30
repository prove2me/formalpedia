-- Prove2me | solution 1 for Montgomery.sum_cliqueBound_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:50:01.093769+00:00
-- url     : https://prove2.me/submissions/3588241d-ec0c-4d9c-a3c5-7447a19e2cd7

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_47.hex_ab.Thm_Montgomery_sum_card_inter
public import Theorems.hex_62.hex_38.Thm_Montgomery_sum_choose_two_card_inter
public import Theorems.hex_2d.hex_37.Thm_Montgomery_cliqueBound_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} (hG : IsPartite G part) (hn : 0 < n)
    (hk : (0 : ℝ) < k G part univ)
    (hz2 : ∀ x y, G.Adj x y → (zPair r G x y : ℝ) ≤ 2 * (k G part univ / n ^ 2))
    (hv2 : ∀ x, (zVert r G x : ℝ) ≤ 2 * (k G part univ / n))
    {K' : Finset V} (hK' : K' ∈ G.cliqueFinset r) :
    ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K' ≤ 31000 * n ^ 2 * r ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hcardK' : #K' = r := (SimpleGraph.mem_cliqueFinset_iff.1 hK').2
  have hC : (#(G.cliqueFinset r) : ℝ) = k G part univ := by
    rw [k, cl_univ hG]
  -- the first overlap sum
  have hS1 : ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) ≤ r * (2 * (k G part univ / n)) := by
    have := sum_card_inter (G := G) (r := r) K'
    have hcast : ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) = ∑ x ∈ K', (zVert r G x : ℝ) := by
      exact_mod_cast this
    rw [hcast]
    calc ∑ x ∈ K', (zVert r G x : ℝ) ≤ ∑ _x ∈ K', 2 * (k G part univ / n : ℝ) :=
          sum_le_sum fun x _ => hv2 x
      _ = r * (2 * (k G part univ / n)) := by rw [sum_const, nsmul_eq_mul, hcardK']
  -- the second overlap sum
  have hS2 : ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ) ≤
      r ^ 2 * (k G part univ / n ^ 2) := by
    have := sum_choose_two_card_inter (G := G) (r := r) K'
    have hcast : ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ) =
        ∑ e ∈ K'.powersetCard 2, (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ) := by
      exact_mod_cast this
    rw [hcast]
    have he : ∀ e ∈ K'.powersetCard 2,
        (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ) ≤ 2 * (k G part univ / n ^ 2) := by
      intro e he
      rw [mem_powersetCard, card_eq_two] at he
      obtain ⟨heK, a, b, hab, rfl⟩ := he
      have ha : a ∈ K' := heK (by simp)
      have hb : b ∈ K' := heK (by simp)
      have hadj : G.Adj a b := (SimpleGraph.mem_cliqueFinset_iff.1 hK').1 ha hb hab
      have : ({K ∈ G.cliqueFinset r | {a, b} ⊆ K} : Finset (Finset V)) =
          {K ∈ G.cliqueFinset r | a ∈ K ∧ b ∈ K} := by
        ext K
        simp [insert_subset_iff]
      rw [this]
      exact hz2 a b hadj
    have hch : ((r.choose 2 : ℕ) : ℝ) * 2 ≤ r ^ 2 := by
      rw [Nat.cast_choose_two]
      nlinarith
    have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := by positivity
    calc ∑ e ∈ K'.powersetCard 2, (#{K ∈ G.cliqueFinset r | e ⊆ K} : ℝ)
        ≤ ∑ _e ∈ K'.powersetCard 2, 2 * (k G part univ / n ^ 2 : ℝ) := sum_le_sum he
      _ = (r.choose 2 : ℕ) * (2 * (k G part univ / n ^ 2)) := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, hcardK']
      _ ≤ r ^ 2 * (k G part univ / n ^ 2) := by nlinarith
  have hsplit : ∑ K ∈ G.cliqueFinset r, (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r *
        (#(K' ∩ K) : ℝ) + 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ =
      (10 ^ 3 * n ^ 2 * r ^ 2 * #(G.cliqueFinset r) +
        10 ^ 4 * n ^ 3 * r * ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K) : ℝ) +
        10 ^ 4 * n ^ 4 * ∑ K ∈ G.cliqueFinset r, ((#(K' ∩ K)).choose 2 : ℝ)) /
        k G part univ := by
    rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← mul_sum]
    ring
  calc ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K'
      ≤ ∑ K ∈ G.cliqueFinset r, (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r *
        (#(K' ∩ K) : ℝ) + 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ :=
        sum_le_sum fun K _ => cliqueBound_le hk K K'
    _ = _ := hsplit
    _ ≤ (10 ^ 3 * n ^ 2 * r ^ 2 * k G part univ +
          10 ^ 4 * n ^ 3 * r * (r * (2 * (k G part univ / n))) +
          10 ^ 4 * n ^ 4 * (r ^ 2 * (k G part univ / n ^ 2))) / k G part univ := by
        rw [hC]
        gcongr
    _ = 31000 * n ^ 2 * r ^ 2 := by
        field_simp
        ring
end Montgomery
