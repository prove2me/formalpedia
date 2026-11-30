-- Prove2me | solution 1 for Montgomery.abs_zPair_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:34:18.008048+00:00
-- url     : https://prove2.me/submissions/39607318-0638-4ce8-8362-69379dbd964e

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_92.hex_10.Thm_Montgomery_card_cl_superset
public import Theorems.hex_5b.hex_27.Thm_Montgomery_card_cl_through_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
public import Theorems.hex_cf.hex_79.Thm_Montgomery_k_le_mul_k_erase
public import Theorems.hex_b1.hex_98.Thm_Montgomery_mul_k_erase_le

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hr : 3 ≤ r)
    (hδ : δ * (8 * r) ≤ 1) (hn : 0 < n) {x y : V} (hxy : G.Adj x y) :
    |(zPair r G x y : ℝ) - k G part univ / n ^ 2| ≤
      9 * δ * r * (k G part univ / n ^ 2) := by
  have hG := hD.partite
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδr8 : δ * r ≤ 1 / 8 := by linarith
  have hδr : δ * r ≤ 1 / 2 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := hn'.le
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  obtain ⟨i, hi⟩ : ∃ i, part x = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, part y = j := ⟨_, rfl⟩
  have hij : i ≠ j := by rw [← hi, ← hj]; exact hG x y hxy
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = (univ.erase i).erase j := ⟨_, rfl⟩
  have hjmem : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  -- the cliques through `xy` are the cliques of `cl J` in the common neighbourhood
  have hzA : zPair r G x y = #{T ∈ cl G part J | ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
    have hs : ({x, y} : Finset V) ∈ cl G part {i, j} := by
      rw [mem_cl_iff hG]
      refine ⟨?_, by simp [image_insert, hi, hj]⟩
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => hxy
    have h := card_cl_superset hG (subset_univ {i, j}) hs
    have hJ' : (univ : Finset (Fin r)) \ {i, j} = J := by
      ext l
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, hJ, mem_erase]
      tauto
    have e1 : ({K ∈ G.cliqueFinset r | x ∈ K ∧ y ∈ K} : Finset (Finset V)) =
        {K ∈ G.cliqueFinset r | {x, y} ⊆ K} := by
      ext K
      simp [insert_subset_iff]
    have e2 : ({T ∈ cl G part J | ∀ t ∈ T, ∀ a ∈ ({x, y} : Finset V), G.Adj a t} :
        Finset (Finset V)) = {T ∈ cl G part J | ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
      ext T
      simp
    rw [hJ'] at h
    rw [zPair, e1, ← cl_univ hG, h, e2]
  -- the cliques of `cl J` that are not in the common neighbourhood
  have hfil := card_filter_add_card_filter_not
    (s := cl G part J) (fun T => ∀ t ∈ T, G.Adj x t ∧ G.Adj y t)
  have hbad : ∀ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) ≤ 2 * δ * n := by
    intro l hl
    rw [hJ] at hl
    have hlj : l ≠ j := (mem_erase.1 hl).1
    have hli : l ≠ i := (mem_erase.1 (mem_erase.1 hl).2).1
    have hsub : {z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} ⊆
        (P part l \ nbrIn G part x l) ∪ (P part l \ nbrIn G part y l) := by
      intro z hz
      simp only [mem_filter, P, mem_univ, true_and, nbrIn, mem_union, mem_sdiff,
        not_and_or] at hz ⊢
      tauto
    have hx := card_sdiff_nbrIn_le hD x l (by rw [hi]; exact hli)
    have hy := card_sdiff_nbrIn_le hD y l (by rw [hj]; exact hlj)
    calc (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ)
        ≤ #((P part l \ nbrIn G part x l) ∪ (P part l \ nbrIn G part y l)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ #(P part l \ nbrIn G part x l) + #(P part l \ nbrIn G part y l) := by
          exact_mod_cast card_union_le _ _
      _ ≤ δ * n + δ * n := add_le_add hx hy
      _ = 2 * δ * n := by ring
  have hcover : {T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} ⊆
      J.biUnion fun l => {z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)}.biUnion
        fun z => {T ∈ cl G part J | z ∈ T} := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTJ, hnot⟩ := hT
    push Not at hnot
    obtain ⟨t, htT, ht⟩ := hnot
    have hTJ' := (mem_cl_iff hG).1 hTJ
    rw [mem_biUnion]
    refine ⟨part t, ?_, ?_⟩
    · rw [← hTJ'.2]
      exact mem_image_of_mem part htT
    · rw [mem_biUnion]
      refine ⟨t, mem_filter.2 ⟨by simp [P], fun h => ht h.1 h.2⟩, mem_filter.2 ⟨hTJ, htT⟩⟩
  have hbadcard : (#{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} : ℝ) ≤
      r * (2 * δ * (1 + 2 * δ * r)) * k G part J := by
    have h1 := (card_le_card hcover).trans card_biUnion_le
    have h2 : ∀ l ∈ J, #({z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)}.biUnion
        fun z => {T ∈ cl G part J | z ∈ T}) ≤
          #{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} * k G part (J.erase l) := by
      intro l hl
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      have hzl : part z = l := by
        simp only [mem_filter, P, mem_univ, true_and] at hz
        exact hz.1
      have := card_cl_through_le hG J z (by rw [hzl]; exact hl)
      rwa [hzl] at this
    have h3 : ∀ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) *
        k G part (J.erase l) ≤ 2 * δ * (1 + 2 * δ * r) * k G part J := by
      intro l hl
      have hs := mul_k_erase_le hD hδr J hl
      have hk0 : (0 : ℝ) ≤ k G part (J.erase l) := Nat.cast_nonneg _
      calc (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) * k G part (J.erase l)
          ≤ (2 * δ * n) * k G part (J.erase l) := mul_le_mul_of_nonneg_right (hbad l hl) hk0
        _ = 2 * δ * (n * k G part (J.erase l)) := by ring
        _ ≤ 2 * δ * ((1 + 2 * δ * r) * k G part J) :=
            mul_le_mul_of_nonneg_left hs (by linarith)
        _ = _ := by ring
    have hJcard : (#J : ℝ) ≤ r := by
      have : #J ≤ r := (card_le_univ J).trans (by simp)
      exact_mod_cast this
    have hKJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    calc (#{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} : ℝ)
        ≤ ∑ l ∈ J, (#{z ∈ P part l | ¬ (G.Adj x z ∧ G.Adj y z)} : ℝ) * k G part (J.erase l) := by
          exact_mod_cast h1.trans (sum_le_sum h2)
      _ ≤ ∑ _l ∈ J, 2 * δ * (1 + 2 * δ * r) * (k G part J : ℝ) := sum_le_sum h3
      _ = #J * (2 * δ * (1 + 2 * δ * r) * k G part J) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ r * (2 * δ * (1 + 2 * δ * r) * k G part J) :=
          mul_le_mul_of_nonneg_right hJcard
            (mul_nonneg (mul_nonneg (by linarith) h1p) hKJ0)
      _ = _ := by ring
  -- `k_J` against `k / n²`
  have u1 := mul_k_erase_le hD hδr (univ.erase i) hjmem
  have u2 := mul_k_erase_le hD hδr univ (mem_univ i)
  have l1 := k_le_mul_k_erase hD univ (mem_univ i)
  have l2 := k_le_mul_k_erase hD (univ.erase i) hjmem
  rw [← hJ] at u1 l2
  have hup : (n : ℝ) ^ 2 * k G part J ≤ (1 + 2 * δ * r) ^ 2 * k G part univ := by
    have a1 := mul_le_mul_of_nonneg_left u1 hn0
    have a2 := mul_le_mul_of_nonneg_left u2 h1p
    nlinarith [a1, a2]
  have hlo : (k G part univ : ℝ) ≤ n ^ 2 * k G part J := by
    have a1 := mul_le_mul_of_nonneg_left l2 hn0
    nlinarith [l1, a1]
  have hn2 : (0 : ℝ) < n ^ 2 := pow_pos hn' 2
  have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := div_nonneg (Nat.cast_nonneg _) hn2.le
  have hKJ_up : (k G part J : ℝ) ≤ (1 + 2 * δ * r) ^ 2 * (k G part univ / n ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hn2]
    nlinarith [hup]
  have hKJ_lo : (k G part univ / n ^ 2 : ℝ) ≤ k G part J := by
    rw [div_le_iff₀ hn2]
    nlinarith [hlo]
  have hfilR : (k G part J : ℝ) = zPair r G x y +
      #{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} := by
    rw [hzA]
    unfold k
    exact_mod_cast hfil.symm
  have hbad0 : (0 : ℝ) ≤ #{T ∈ cl G part J | ¬ ∀ t ∈ T, G.Adj x t ∧ G.Adj y t} :=
    Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · -- lower bound
    have f2 : r * (2 * δ * (1 + 2 * δ * r)) ≤ 3 * (δ * r) := by
      nlinarith [mul_nonneg hδ0 hr0]
    have f3 := mul_le_mul_of_nonneg_right f2 (Nat.cast_nonneg (k G part J) : (0 : ℝ) ≤ _)
    have f4 : (1 - 3 * (δ * r)) * (k G part univ / n ^ 2) ≤ (1 - 3 * (δ * r)) * k G part J :=
      mul_le_mul_of_nonneg_left hKJ_lo (by linarith)
    have f5 : 0 ≤ δ * r * (k G part univ / n ^ 2) := mul_nonneg (mul_nonneg hδ0 hr0) hA0
    nlinarith [f3, f4, f5, hbadcard, hfilR]
  · -- upper bound
    have e3 : (1 + 2 * δ * r) ^ 2 ≤ 1 + 9 * (δ * r) := by
      nlinarith [mul_nonneg hδ0 hr0]
    have e4 := mul_le_mul_of_nonneg_right e3 hA0
    nlinarith [e4, hKJ_up, hfilR, hbad0]
end Montgomery
