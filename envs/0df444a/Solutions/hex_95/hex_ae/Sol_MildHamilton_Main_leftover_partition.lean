-- Prove2me | solution 1 for MildHamilton.Main.leftover_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:24:34.596078+00:00
-- url     : https://prove2.me/submissions/8d9eb50d-537a-4cfe-b246-35a4886bc843

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral

open Finset

namespace MHx_HG

open Classical

/-- ratio of binomials -/
lemma choose_ratio (n s : ℕ) (hs : s ≤ n) : ∀ j, j ≤ s →
    ((n - j).choose (s - j) : ℝ) * (n : ℝ) ^ j ≤ (s : ℝ) ^ j * (n.choose s : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ s := by omega
    have h1 := ih hj'
    -- (n-j) * choose (n-j-1) (s-j-1) = choose (n-j) (s-j) * (s-j)
    have key : ((n - j : ℕ) : ℝ) * ((n - (j + 1)).choose (s - (j + 1)) : ℝ) =
        ((n - j).choose (s - j) : ℝ) * ((s - j : ℕ) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (n - (j + 1)) (s - (j + 1))
      have e1 : n - (j + 1) + 1 = n - j := by omega
      have e2 : s - (j + 1) + 1 = s - j := by omega
      rw [e1, e2] at this
      exact_mod_cast this
    have hnj : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
      have : 0 < n - j := by omega
      exact_mod_cast this
    have hcast1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
    have hjs : (j : ℝ) < s := by exact_mod_cast (show j < s by omega)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hc0 : (0 : ℝ) ≤ ((n - j).choose (s - j) : ℝ) := by positivity
    -- multiply target by (n-j) > 0
    rw [← mul_le_mul_iff_of_pos_left hnj]
    calc ((n - j : ℕ) : ℝ) * (((n - (j + 1)).choose (s - (j + 1)) : ℝ) * (n : ℝ) ^ (j + 1))
        = ((n - j).choose (s - j) : ℝ) * ((s : ℝ) - j) * (n : ℝ) ^ (j + 1) := by
          rw [← mul_assoc, key, hcast2]
      _ = (((n - j).choose (s - j) : ℝ) * (n : ℝ) ^ j) * (((s : ℝ) - j) * n) := by ring
      _ ≤ ((s : ℝ) ^ j * (n.choose s : ℝ)) * (((s : ℝ) - j) * n) := by
          apply mul_le_mul_of_nonneg_right h1
          have : (0:ℝ) ≤ (s : ℝ) - j := by linarith
          positivity
      _ ≤ ((s : ℝ) ^ j * (n.choose s : ℝ)) * (s * ((n : ℝ) - j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hj0 : (0:ℝ) ≤ j := by positivity
          nlinarith
      _ = ((n - j : ℕ) : ℝ) * ((s : ℝ) ^ (j + 1) * (n.choose s : ℝ)) := by
          rw [hcast1]; ring

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma superset_count_le (S : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) :
    (((powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U)).card : ℝ) ≤
      ((s : ℝ) / Fintype.card α) ^ S.card * ((Fintype.card α).choose s : ℝ) := by
  set n := Fintype.card α
  by_cases hSs : S.card ≤ s
  · have heq : (powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U) =
        (powersetCard (s - S.card) (univ \ S)).image (fun T => T ∪ S) := by
      ext U
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
      constructor
      · rintro ⟨hU, hSU⟩
        refine ⟨U \ S, ⟨?_, ?_⟩, ?_⟩
        · exact sdiff_subset_sdiff (subset_univ _) le_rfl
        · rw [card_sdiff_of_subset hSU, hU]
        · exact sdiff_union_of_subset hSU
      · rintro ⟨T, ⟨hT, hTc⟩, rfl⟩
        refine ⟨?_, subset_union_right⟩
        have hd : Disjoint T S := by
          rw [disjoint_left]; intro x hx hxS
          have := hT hx; simp at this; exact this hxS
        rw [card_union_of_disjoint hd, hTc]; omega
    rw [heq, card_image_of_injOn]
    · rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]
      have h := choose_ratio n s hs S.card hSs
      rcases Nat.eq_zero_or_pos S.card with hz | hz
      · rw [hz]; simp; exact le_rfl
      have hn : 0 < n := by omega
      have hnr : (0:ℝ) < (n:ℝ) ^ S.card := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hnr]
      exact h
    · intro T1 hT1 T2 hT2 h12
      simp only [Finset.mem_coe, mem_powersetCard] at hT1 hT2
      have d1 : Disjoint T1 S := by
        rw [disjoint_left]; intro x hx hxS; have := hT1.1 hx; simp at this; exact this hxS
      have d2 : Disjoint T2 S := by
        rw [disjoint_left]; intro x hx hxS; have := hT2.1 hx; simp at this; exact this hxS
      simp only at h12
      rw [← union_sdiff_cancel_right d1, ← union_sdiff_cancel_right d2, h12]
  · have : (powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U) = ∅ := by
      ext U
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, notMem_empty, iff_false,
        not_and]
      intro hU hSU
      have := card_le_card hSU
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- moment generating bound -/
lemma mgf_bound (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (f g : ℝ) (hf : 0 ≤ f)
    (hg : 0 ≤ g) :
    ∑ U ∈ powersetCard s (univ : Finset α), ∏ u ∈ N, ((if u ∈ U then f else 0) + g) ≤
      (g + f * ((s : ℝ) / Fintype.card α)) ^ N.card * ((Fintype.card α).choose s : ℝ) := by
  set p : ℝ := (s : ℝ) / Fintype.card α
  have hp : 0 ≤ p := by positivity
  calc ∑ U ∈ powersetCard s (univ : Finset α), ∏ u ∈ N, ((if u ∈ U then f else 0) + g)
      = ∑ U ∈ powersetCard s (univ : Finset α), ∑ t ∈ N.powerset,
          (if t ⊆ U then f ^ t.card else 0) * g ^ (N \ t).card := by
        refine sum_congr rfl (fun U _ => ?_)
        rw [prod_add]
        refine sum_congr rfl (fun t _ => ?_)
        rw [prod_ite_zero, prod_const, prod_const]
        congr 1
    _ = ∑ t ∈ N.powerset, (f ^ t.card * g ^ (N \ t).card) *
          (((powersetCard s (univ : Finset α)).filter (fun U => t ⊆ U)).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl (fun t _ => ?_)
        rw [← sum_boole, mul_sum]
        refine sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp
    _ ≤ ∑ t ∈ N.powerset, (f ^ t.card * g ^ (N \ t).card) *
          (p ^ t.card * ((Fintype.card α).choose s : ℝ)) := by
        refine sum_le_sum (fun t _ => ?_)
        exact mul_le_mul_of_nonneg_left (superset_count_le t s hs) (by positivity)
    _ = (∑ t ∈ N.powerset, (∏ i ∈ t, f * p) * ∏ i ∈ N \ t, g) *
          ((Fintype.card α).choose s : ℝ) := by
        rw [sum_mul]
        refine sum_congr rfl (fun t _ => ?_)
        rw [prod_const, prod_const, mul_pow]; ring
    _ = (g + f * p) ^ N.card * ((Fintype.card α).choose s : ℝ) := by
        rw [← prod_add (fun _ => f * p) (fun _ => g) N, prod_const]
        congr 1; ring

lemma count_mul_le_sum {β : Type*} (samp : Finset β) (E : β → Prop) (w : β → ℝ)
    (hw : ∀ b ∈ samp, 0 ≤ w b) (c : ℝ) (hc : ∀ b ∈ samp, E b → c ≤ w b) :
    ((samp.filter E).card : ℝ) * c ≤ ∑ b ∈ samp, w b := by
  calc ((samp.filter E).card : ℝ) * c = ∑ b ∈ samp.filter E, c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ samp.filter E, w b := sum_le_sum (fun b hb => by
        rw [mem_filter] at hb; exact hc b hb.1 hb.2)
    _ ≤ ∑ b ∈ samp, w b := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => hw b hb)

lemma exp_card_eq (N U : Finset α) (θ : ℝ) :
    Real.exp (θ * ((U ∩ N).card : ℝ)) = ∏ u ∈ N, ((if u ∈ U then Real.exp θ - 1 else 0) + 1) := by
  have : ∀ u ∈ N, ((if u ∈ U then Real.exp θ - 1 else 0) + 1) =
      Real.exp (θ * (if u ∈ U then (1:ℝ) else 0)) := by
    intro u _; split_ifs <;> simp
  rw [prod_congr rfl this, ← Real.exp_sum, ← mul_sum, sum_boole]
  congr 4
  ext x; simp [and_comm]

/-- upper Chernoff, generic θ -/
lemma upper_gen (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (θ x : ℝ) (hθ : 0 ≤ θ) :
    (((powersetCard s (univ : Finset α)).filter (fun U => x ≤ ((U ∩ N).card : ℝ))).card : ℝ) ≤
      Real.exp (((N.card : ℝ) * s / Fintype.card α) * (Real.exp θ - 1) - θ * x) *
        ((powersetCard s (univ : Finset α)).card : ℝ) := by
  set μ := (N.card : ℝ) * s / Fintype.card α
  have hsum := mgf_bound N s hs (Real.exp θ - 1) 1 (by linarith [Real.add_one_le_exp θ]) zero_le_one
  have hcnt := count_mul_le_sum (powersetCard s (univ : Finset α)) (fun U => x ≤ ((U ∩ N).card : ℝ))
    (fun U => Real.exp (θ * ((U ∩ N).card : ℝ))) (fun _ _ => (Real.exp_pos _).le)
    (Real.exp (θ * x)) (fun U _ hU => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU hθ))
  simp_rw [exp_card_eq N _ θ] at hcnt
  have hbase : (1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α)) ^ N.card ≤ Real.exp (μ * (Real.exp θ - 1)) := by
    have h0 : 0 ≤ 1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α) := by
      have : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
      positivity
    calc (1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α)) ^ N.card
        ≤ (Real.exp ((Real.exp θ - 1) * ((s : ℝ) / Fintype.card α))) ^ N.card := by
          apply pow_le_pow_left₀ h0
          linarith [Real.add_one_le_exp ((Real.exp θ - 1) * ((s : ℝ) / Fintype.card α))]
      _ = Real.exp (μ * (Real.exp θ - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [μ]; ring
  rw [card_powersetCard, card_univ]
  have hepos := Real.exp_pos (θ * x)
  have key : (((powersetCard s (univ : Finset α)).filter (fun U => x ≤ ((U ∩ N).card : ℝ))).card : ℝ) *
      Real.exp (θ * x) ≤ Real.exp (μ * (Real.exp θ - 1)) * ((Fintype.card α).choose s : ℝ) := by
    refine hcnt.trans (hsum.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [add_comm] using hbase
  rw [show μ * (Real.exp θ - 1) - θ * x = μ * (Real.exp θ - 1) + (-(θ * x)) by ring, Real.exp_add,
    mul_comm (Real.exp (μ * (Real.exp θ - 1))), mul_assoc, Real.exp_neg]
  rw [le_inv_mul_iff₀ hepos]
  linarith [key]

lemma tail3 (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (x : ℝ)
    (hx : 7 * ((N.card : ℝ) * s / Fintype.card α) ≤ x) :
    MildHamilton.Main.UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
      (fun U => x ≤ ((U ∩ N).card : ℝ)) (Real.exp (-x)) := by
  have hμ : 0 ≤ (N.card : ℝ) * s / Fintype.card α := by positivity
  have hcard0 : (0:ℝ) ≤ ((powersetCard s (univ : Finset α)).card : ℝ) := by positivity
  unfold MildHamilton.Main.UniformProbLE
  have h := upper_gen N s hs 2 x (by norm_num)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ?_ hcard0))
  · congr 2
  · apply Real.exp_le_exp.mpr
    have he : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    nlinarith

end MHx_HG

namespace MHx_HG

open Classical

lemma fibre_count {G β : Type*} [Fintype G] [Group G] (F : G → β) (S : Finset β)
    (hF : ∀ g, F g ∈ S)
    (hT : ∀ b ∈ S, ∀ b' ∈ S, ∃ τ : G, ∀ g, F g = b → F (τ * g) = b')
    (P : β → Prop) :
    ((univ : Finset G).filter (fun g => P (F g))).card * S.card =
      (S.filter P).card * Fintype.card G := by
  set fib : β → Finset G := fun b => (univ : Finset G).filter (fun g => F g = b) with hfib
  have hle : ∀ b ∈ S, ∀ b' ∈ S, (fib b).card ≤ (fib b').card := by
    intro b hb b' hb'
    obtain ⟨τ, hτ⟩ := hT b hb b' hb'
    refine card_le_card_of_injOn (fun g => τ * g) ?_ ?_
    · intro g hg
      simp only [hfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      exact hτ g hg
    · intro g1 _ g2 _ h
      exact mul_left_cancel h
  set c := (fib (F 1)).card
  have hc : ∀ b ∈ S, (fib b).card = c :=
    fun b hb => le_antisymm (hle b hb _ (hF 1)) (hle _ (hF 1) b hb)
  have hG : Fintype.card G = S.card * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := F) (t := S) (fun g _ => hF g)]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
  have hA : ((univ : Finset G).filter (fun g => P (F g))).card = (S.filter P).card * c := by
    rw [card_eq_sum_card_fiberwise (f := F) (t := S.filter P)]
    · rw [show (S.filter P).card * c = ∑ b ∈ S.filter P, c by rw [sum_const, smul_eq_mul]]
      refine sum_congr rfl (fun b hb => ?_)
      rw [← hc b (mem_filter.mp hb).1]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and, hfib]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (mem_filter.mp hb).2, h⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hF g, hg⟩
  rw [hA, hG]; ring

lemma transfer {G β : Type*} [Fintype G] [Group G] (F : G → β) (S : Finset β)
    (hF : ∀ g, F g ∈ S)
    (hT : ∀ b ∈ S, ∀ b' ∈ S, ∃ τ : G, ∀ g, F g = b → F (τ * g) = b')
    (P : β → Prop) (x : ℝ) (h : MildHamilton.Main.UniformProbLE S P x) :
    MildHamilton.Main.UniformProbLE (univ : Finset G) (fun g => P (F g)) x := by
  unfold MildHamilton.Main.UniformProbLE at h ⊢
  have key := fibre_count F S hF hT P
  have hS : (0 : ℝ) < S.card := by
    have : 0 < S.card := card_pos.mpr ⟨_, hF 1⟩
    exact_mod_cast this
  have key' : (((univ : Finset G).filter (fun g => P (F g))).card : ℝ) * S.card =
      ((S.filter P).card : ℝ) * Fintype.card G := by exact_mod_cast key
  rw [card_univ]
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  have : (((univ : Finset G).filter (fun g => P (F g))).card : ℝ) * S.card ≤
      (x * Fintype.card G) * S.card := by
    rw [key']; nlinarith
  exact le_of_mul_le_mul_right this hS

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma exists_perm_pair (U W U' W' : Finset α) (hUW : Disjoint U W) (hUW' : Disjoint U' W')
    (hU : U.card = U'.card) (hW : W.card = W'.card) :
    ∃ τ : Equiv.Perm α, U.map τ.toEmbedding = U' ∧ W.map τ.toEmbedding = W' := by
  let eU : ↥U ≃ ↥U' := Fintype.equivOfCardEq (by simp [hU])
  let eW : ↥W ≃ ↥W' := Fintype.equivOfCardEq (by simp [hW])
  let e : {x // x ∈ U ∪ W} ≃ {x // x ∈ U' ∪ W'} :=
    (Equiv.Finset.union U W hUW).symm.trans
      ((Equiv.sumCongr eU eW).trans (Equiv.Finset.union U' W' hUW'))
  refine ⟨e.extendSubtype, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_map, Equiv.toEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Equiv.extendSubtype_apply_of_mem e x (mem_union_left _ hx)]
      simp only [e, Equiv.trans_apply]
      rw [Equiv.Finset.union_symm_left hUW hx]
      simp
    · rw [card_map, hU]
  · apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_map, Equiv.toEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Equiv.extendSubtype_apply_of_mem e x (mem_union_right _ hx)]
      simp only [e, Equiv.trans_apply]
      rw [Equiv.Finset.union_symm_right hUW hx]
      simp
    · rw [card_map, hW]

lemma perm_map_mul (I : Finset α) (τ σ : Equiv.Perm α) :
    I.map (τ * σ).toEmbedding = (I.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]; rfl

lemma perm_transfer1 (I : Finset α) (P : Finset α → Prop) (x : ℝ)
    (h : MildHamilton.Main.UniformProbLE (Finset.powersetCard I.card (Finset.univ : Finset α)) P x) :
    MildHamilton.Main.UniformProbLE (Finset.univ : Finset (Equiv.Perm α))
      (fun σ => P (I.map σ.toEmbedding)) x := by
  refine transfer (fun σ : Equiv.Perm α => I.map σ.toEmbedding) _ ?_ ?_ P x h
  · intro σ; simp
  · intro b hb b' hb'
    simp only [mem_powersetCard, subset_univ, true_and] at hb hb'
    obtain ⟨τ, hτ, -⟩ := exists_perm_pair b ∅ b' ∅ (disjoint_empty_right _)
      (disjoint_empty_right _) (by rw [hb, hb']) rfl
    refine ⟨τ, fun σ hσ => ?_⟩
    rw [perm_map_mul, hσ, hτ]

end MHx_HG

namespace MHx_HG

open Classical

noncomputable def blk {α : Type*} (t h : ℕ) (e : α ≃ Fin t × Fin h) (i : ℕ) : Finset α :=
  if hi : 1 ≤ i ∧ i ≤ t then
    (({(⟨i - 1, by omega⟩ : Fin t)} : Finset (Fin t)) ×ˢ (univ : Finset (Fin h))).map
      e.symm.toEmbedding
  else ∅

lemma blk_card {α : Type*} (t h : ℕ) (e : α ≃ Fin t × Fin h) (i : ℕ) (hi : i ∈ Icc 1 t) :
    (blk t h e i).card = h := by
  rw [mem_Icc] at hi
  unfold blk
  rw [dif_pos hi, card_map, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

lemma blk_disj {α : Type*} (t h : ℕ) (e : α ≃ Fin t × Fin h) (i j : ℕ) (hi : i ∈ Icc 1 t)
    (hj : j ∈ Icc 1 t) (hij : i ≠ j) : Disjoint (blk t h e i) (blk t h e j) := by
  rw [mem_Icc] at hi hj
  unfold blk
  rw [dif_pos hi, dif_pos hj, disjoint_map, disjoint_product]
  left
  rw [disjoint_singleton]
  intro heq
  apply hij
  have := Fin.mk.inj_iff.mp heq
  omega

lemma nbr_map {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (v : V)
    (Y : Finset {x // x ∈ P}) :
    MildHamilton.Main.nbrCount G v (Y.map (Function.Embedding.subtype _)) =
      (Y ∩ univ.filter (fun a : {x // x ∈ P} => G.Adj v a)).card := by
  unfold MildHamilton.Main.nbrCount
  rw [filter_map, card_map]
  congr 1
  ext a
  simp only [mem_filter, mem_inter, mem_univ, true_and, Function.comp_apply]
  exact Iff.rfl

end MHx_HG

open MHx_HG in
open Classical in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) (t h : ℕ) (ht : 1 ≤ t) (hP : P.card = t * h) (θ : ℝ)
    (hθ : 2 * Real.log (Fintype.card V) + 1 ≤ θ)
    (hmean : ∀ v, 7 * (MildHamilton.Main.nbrCount G v P : ℝ) ≤ θ * t) :
    ∃ X : ℕ → Finset V, (∀ i ∈ Finset.Icc 1 t, X i ⊆ P ∧ (X i).card = h) ∧
      (∀ i ∈ Finset.Icc 1 t, ∀ j ∈ Finset.Icc 1 t, i ≠ j → Disjoint (X i) (X j)) ∧
      (Finset.Icc 1 t).biUnion X = P ∧
      ∀ v, ∀ i ∈ Finset.Icc 1 t, (MildHamilton.Main.nbrCount G v (X i) : ℝ) ≤ θ := by
  have hlog0 : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  have hθ1 : 1 ≤ θ := by linarith
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · have hP0 : P = ∅ := by rw [← card_eq_zero, hP, h0, mul_zero]
    refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_⟩
    · intro i _; simp [h0]
    · intro i _ j _ _; simp
    · rw [hP0]; ext x; simp
    · intro v i _; simp [MildHamilton.Main.nbrCount]; linarith
  have hα : Fintype.card {x // x ∈ P} = t * h := by rw [Fintype.card_coe, hP]
  let e : {x // x ∈ P} ≃ Fin t × Fin h :=
    Fintype.equivOfCardEq (by rw [hα, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  let N : V → Finset {x // x ∈ P} := fun v => univ.filter (fun a : {x // x ∈ P} => G.Adj v a)
  let cnt : Equiv.Perm {x // x ∈ P} → V → ℕ → ℝ := fun σ v i =>
    ((((blk t h e i).map σ.toEmbedding) ∩ N v).card : ℝ)
  have hNv : ∀ v, (N v).card = MildHamilton.Main.nbrCount G v P := by
    intro v
    have := nbr_map G P v univ
    have hm : (univ : Finset {x // x ∈ P}).map (Function.Embedding.subtype _) = P := by
      ext x; simp
    rw [univ_inter, hm] at this
    rw [this]
    congr 1
    ext x; simp [N]
  have hbad : ∀ v, ∀ i ∈ Icc 1 t,
      (((univ : Finset (Equiv.Perm {x // x ∈ P})).filter (fun σ => θ ≤ cnt σ v i)).card : ℝ) ≤
        Real.exp (-θ) * (Fintype.card (Equiv.Perm {x // x ∈ P}) : ℝ) := by
    intro v i hi
    have h3 := tail3 (N v) (blk t h e i).card (by rw [blk_card t h e i hi, hα]; nlinarith) θ (by
      rw [blk_card t h e i hi, hα, hNv v]
      have hh : (0:ℝ) < h := by exact_mod_cast hpos
      have ht' : (0:ℝ) < t := by exact_mod_cast ht
      rw [Nat.cast_mul, show (MildHamilton.Main.nbrCount G v P : ℝ) * h / (t * h) =
        (MildHamilton.Main.nbrCount G v P : ℝ) / t by field_simp]
      rw [mul_div_assoc', div_le_iff₀ ht']
      exact hmean v)
    have h4 := perm_transfer1 (blk t h e i) _ _ h3
    unfold MildHamilton.Main.UniformProbLE at h4
    rw [card_univ] at h4
    exact h4
  -- union bound
  set U := (univ : Finset V).biUnion (fun v => (Icc 1 t).biUnion (fun i =>
      (univ : Finset (Equiv.Perm {x // x ∈ P})).filter (fun σ => θ ≤ cnt σ v i))) with hU
  have hn : (t : ℝ) ≤ Fintype.card V := by
    have : t ≤ Fintype.card V := by
      calc t ≤ t * h := Nat.le_mul_of_pos_right t hpos
        _ = P.card := hP.symm
        _ ≤ Fintype.card V := card_le_univ P
    exact_mod_cast this
  have hn0 : (0:ℝ) < Fintype.card V := by
    have : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hPc : (0:ℝ) < (Fintype.card (Equiv.Perm {x // x ∈ P}) : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm {x // x ∈ P}) := Fintype.card_pos
    exact_mod_cast this
  have hUcard : (U.card : ℝ) < (Fintype.card (Equiv.Perm {x // x ∈ P}) : ℝ) := by
    have h1 : (U.card : ℝ) ≤ ∑ v : V, ∑ i ∈ Icc 1 t,
        ((((univ : Finset (Equiv.Perm {x // x ∈ P})).filter (fun σ => θ ≤ cnt σ v i)).card : ℝ)) := by
      have h3 : ∀ v ∈ (univ : Finset V), ((Icc 1 t).biUnion (fun i =>
          (univ : Finset (Equiv.Perm {x // x ∈ P})).filter (fun σ => θ ≤ cnt σ v i))).card ≤
          ∑ i ∈ Icc 1 t, ((univ : Finset (Equiv.Perm {x // x ∈ P})).filter
            (fun σ => θ ≤ cnt σ v i)).card := fun v _ => card_biUnion_le
      have h4 := card_biUnion_le.trans (sum_le_sum h3)
      rw [← hU] at h4
      exact_mod_cast h4
    have h2 : ∑ v : V, ∑ i ∈ Icc 1 t,
        ((((univ : Finset (Equiv.Perm {x // x ∈ P})).filter (fun σ => θ ≤ cnt σ v i)).card : ℝ)) ≤
        ∑ v : V, ∑ i ∈ Icc 1 t, Real.exp (-θ) * (Fintype.card (Equiv.Perm {x // x ∈ P}) : ℝ) :=
      sum_le_sum (fun v _ => sum_le_sum (fun i hi => hbad v i hi))
    rw [sum_const, sum_const, card_univ, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul] at h2
    have hexp : (Fintype.card V : ℝ) * t * Real.exp (-θ) < 1 := by
      have hsq : (Fintype.card V : ℝ) * Fintype.card V = Real.exp (2 * Real.log (Fintype.card V)) := by
        rw [show 2 * Real.log (Fintype.card V) = Real.log (Fintype.card V) + Real.log (Fintype.card V)
          by ring, Real.exp_add, Real.exp_log hn0]
      have hle : (Fintype.card V : ℝ) * t * Real.exp (-θ) ≤
          (Fintype.card V : ℝ) * Fintype.card V * Real.exp (-θ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hn hn0.le
      rw [hsq, ← Real.exp_add] at hle
      have : Real.exp (2 * Real.log (Fintype.card V) + -θ) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have : (((t + 1 - 1 : ℕ) : ℝ)) = t := by rw [Nat.add_sub_cancel]
    rw [this] at h2
    nlinarith [h1, h2, hexp, hPc]
  obtain ⟨σ, -, hσ⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ) (by
    rw [card_univ]; exact_mod_cast hUcard)
  refine ⟨fun i => ((blk t h e i).map σ.toEmbedding).map (Function.Embedding.subtype _), ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact a.2
    · rw [card_map, card_map, blk_card t h e i hi]
  · intro i hi j hj hij
    rw [disjoint_map, disjoint_map]
    exact blk_disj t h e i j hi hj hij
  · apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_biUnion, mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨i, -, a, -, rfl⟩ := hx
      exact a.2
    · rw [card_biUnion]
      · rw [sum_congr rfl (fun i hi => by rw [card_map, card_map, blk_card t h e i hi]), sum_const,
          Nat.card_Icc, smul_eq_mul, hP, Nat.add_sub_cancel]
      · intro i hi j hj hij
        simp only [Function.onFun]
        rw [disjoint_map, disjoint_map]
        exact blk_disj t h e i j hi hj hij
  · intro v i hi
    have hc : (MildHamilton.Main.nbrCount G v
        (((blk t h e i).map σ.toEmbedding).map (Function.Embedding.subtype _)) : ℝ) = cnt σ v i := by
      rw [nbr_map]
      simp only [cnt]
      congr 2
      ext x; simp [N]
    simp only at hc ⊢
    rw [hc]
    by_contra hcon
    rw [not_le] at hcon
    apply hσ
    rw [hU, mem_biUnion]; refine ⟨v, mem_univ _, ?_⟩
    rw [mem_biUnion]; refine ⟨i, hi, ?_⟩
    rw [mem_filter]; exact ⟨mem_univ _, hcon.le⟩
