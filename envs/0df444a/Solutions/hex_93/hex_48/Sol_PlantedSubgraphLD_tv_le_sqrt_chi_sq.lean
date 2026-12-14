-- Prove2me | solution 1 for PlantedSubgraphLD.tv_le_sqrt_chi_sq
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:39.514203+00:00
-- url     : https://prove2.me/submissions/8be41dde-bb74-44ac-9ee5-7658636436e0

import Mathlib
import Definitions.hex_63.hex_a0.Def_PlantedSubgraphLD_noisedPlanted
import Definitions.hex_10.hex_40.Def_PlantedSubgraphLD_l2NormSq
import Definitions.hex_fa.hex_14.Def_PlantedSubgraphLD_tvDist

open PlantedSubgraphLD LPCommunity.SBMRecovery Finset
open scoped Classical

-- A graph is specified uniquely by the subset of its edges listed in increasing order.
private lemma graph_product_sum (n : ℕ) (f : Fin n × Fin n → ℝ) :
    (∑ G : SimpleGraph (Fin n), ∏ p ∈ pairs n,
      if G.Adj p.1 p.2 then f p else 1 - f p) = 1 := by
  calc
    _ = ∏ p ∈ pairs n, (f p + (1 - f p)) := by
      rw [Finset.prod_add]
      refine Finset.sum_bij
        (fun G _ => (pairs n).filter fun p => G.Adj p.1 p.2) ?_ ?_ ?_ ?_
      · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
      · intro G _ H _ he
        have eq : ∀ i j : Fin n, i < j → (G.Adj i j ↔ H.Adj i j) := by
          intro i j hij
          simpa [pairs, hij] using
            (Finset.ext_iff.mp he (i, j))
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact eq i j hij
        · simp
        · rw [G.adj_comm, H.adj_comm]
          exact eq j i hji
      · intro s hs
        have lt_of_mem : ∀ {i j : Fin n}, (i, j) ∈ s → i < j :=
          fun h => (mem_filter.mp (mem_powerset.mp hs h)).2
        refine ⟨SimpleGraph.fromRel (fun i j => (i, j) ∈ s), mem_univ _, ?_⟩
        ext ⟨i, j⟩
        simp only [pairs, mem_filter, mem_univ, true_and, SimpleGraph.fromRel_adj]
        constructor
        · rintro ⟨hij, _, h | h⟩
          · exact h
          · exact (hij.not_gt (lt_of_mem h)).elim
        · intro h
          exact ⟨lt_of_mem h, (lt_of_mem h).ne, Or.inl h⟩
      · intro G _
        rw [Finset.prod_ite]
        have hdiff : pairs n \ ((pairs n).filter fun p => G.Adj p.1 p.2) =
            (pairs n).filter fun p => ¬G.Adj p.1 p.2 := by
          ext p
          simp only [mem_sdiff, mem_filter]
          tauto
        rw [hdiff]
    _ = 1 := by simp

private lemma null_mass (c : ℝ) (n : ℕ) : (∑ G, erdosRenyi c n G) = 1 :=
  graph_product_sum n (fun _ => clamp01 (c / n))

private lemma null_pos (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : c < n)
    (G : SimpleGraph (Fin n)) : 0 < erdosRenyi c n G := by
  have hn' : 0 < (n : ℝ) := hc.trans hn
  have hp := div_pos hc hn'
  have hp' : c / n < 1 := (div_lt_one hn').mpr hn
  simp only [erdosRenyi, edgeWeight, clamp01, min_eq_right hp'.le, max_eq_right hp.le]
  refine prod_pos fun _ _ => ?_
  split
  · exact hp
  · exact sub_pos.mpr hp'

private lemma kernel_mass (c ε : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    (∑ H, noiseKernel c ε n G H) = 1 := by
  let f := fun p : Fin n × Fin n =>
    (1 - ε) * (if G.Adj p.1 p.2 then 1 else 0) + ε * (c / n)
  refine Eq.trans ?_ (graph_product_sum n f)
  refine sum_congr rfl fun H _ => prod_congr rfl fun p _ => ?_
  by_cases hg : G.Adj p.1 p.2 <;> by_cases hh : H.Adj p.1 p.2 <;>
    simp [f, hg, hh] <;> ring

private lemma planted_mass (c : ℝ) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V ≤ n) (Γ : SimpleGraph V) : (∑ H, planted c n Γ H) = 1 := by
  have : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  have hcard : (Fintype.card (V ↪ Fin n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hφ (φ : V ↪ Fin n) :
      (∑ H : SimpleGraph (Fin n), ∑ G : SimpleGraph (Fin n),
        erdosRenyi c n G * (if G ⊔ Γ.map φ = H then 1 else 0)) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [null_mass]
  unfold planted
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hφ]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hcard]

private lemma noised_mass (c ε : ℝ) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V ≤ n) (Γ : SimpleGraph V) :
    (∑ H, noisedPlanted c ε n Γ H) = 1 := by
  unfold noisedPlanted noise
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernel_mass, mul_one]
  exact planted_mass c n hV Γ

-- For a signed mass of total zero, the maximizing event is its nonnegative set.
private lemma signed_tv {α : Type*} [Fintype α] (d : α → ℝ) (hd : ∑ x, d x = 0) :
    (⨆ A : Finset α, |∑ x ∈ A, d x|) = (1 / 2) * ∑ x, |d x| := by
  have hcomp (A : Finset α) : (∑ x ∈ Aᶜ, d x) = -(∑ x ∈ A, d x) :=
    eq_neg_of_add_eq_zero_left ((sum_compl_add_sum A d).trans hd)
  apply le_antisymm
  · apply ciSup_le
    intro A
    have hb := abs_sum_le_sum_abs d Aᶜ
    rw [hcomp, abs_neg] at hb
    rw [← sum_add_sum_compl A (fun x => |d x|)]
    linarith only [hb, abs_sum_le_sum_abs d A]
  · let A := univ.filter fun x => 0 ≤ d x
    refine le_ciSup_of_le (Set.finite_range _).bddAbove A ?_
    have ha : (∑ x ∈ A, |d x|) = ∑ x ∈ A, d x :=
      sum_congr rfl fun _ hx => abs_of_nonneg (mem_filter.mp hx).2
    have hb : (∑ x ∈ Aᶜ, |d x|) = -(∑ x ∈ Aᶜ, d x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => abs_of_neg ?_
      simpa [A] using hx
    rw [← sum_add_sum_compl A (fun x => |d x|), ha, hb, hcomp]
    linarith only [le_abs_self (∑ x ∈ A, d x)]

private lemma finite_tv_bound {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1) (hq : ∀ x, 0 < Q x) :
    tvDist P Q = (1 / 2) * ∑ x, Q x * |likelihoodRatio P Q x - 1| ∧
    (1 / 2) * ∑ x, Q x * |likelihoodRatio P Q x - 1| ≤
      (1 / 2) * Real.sqrt (l2NormSq Q (likelihoodRatio P Q) - 1) := by
  let L := likelihoodRatio P Q
  have hL (x : α) : Q x * L x = P x := mul_div_cancel₀ _ (hq x).ne'
  constructor
  · have hd : ∑ x, (P x - Q x) = 0 := by rw [sum_sub_distrib, hP, hQ, sub_self]
    unfold tvDist
    simp_rw [← sum_sub_distrib]
    rw [signed_tv _ hd]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    change |P x - Q x| = Q x * |L x - 1|
    calc
      _ = |Q x * (L x - 1)| := by rw [mul_sub, hL, mul_one]
      _ = _ := by rw [abs_mul, abs_of_pos (hq x)]
  · have hcenter : (∑ x, Q x * (L x - 1) ^ 2) = l2NormSq Q L - 1 := by
      calc
        _ = ∑ x, (Q x * L x ^ 2 - 2 * P x + Q x) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← hL x]
          ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hP, hQ, l2NormSq]
          ring
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.le_sqrt_of_sq_le
    calc
      (∑ x, Q x * |L x - 1|) ^ 2 ≤ (∑ x, Q x) * ∑ x, Q x * (L x - 1) ^ 2 := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => (hq x).le)
          (fun x _ => mul_nonneg (hq x).le (sq_nonneg _)) ?_
        intro x _
        rw [mul_pow, sq_abs, sq (Q x), mul_assoc]
      _ = _ := by rw [hcenter, hQ, one_mul]

theorem solution (c : ℝ) (hc : 0 < c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (n : ℕ) (hn : c < n) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V ≤ n) (Γ : SimpleGraph V) :
    tvDist (noisedPlanted c ε n Γ) (erdosRenyi c n) =
        (1 / 2) * ∑ G, erdosRenyi c n G *
          |likelihoodRatio (noisedPlanted c ε n Γ) (erdosRenyi c n) G - 1| ∧
    (1 / 2) * ∑ G, erdosRenyi c n G *
          |likelihoodRatio (noisedPlanted c ε n Γ) (erdosRenyi c n) G - 1| ≤
        (1 / 2) * Real.sqrt (l2NormSq (erdosRenyi c n)
          (likelihoodRatio (noisedPlanted c ε n Γ) (erdosRenyi c n)) - 1) := by
  -- Conservation of total mass holds algebraically for every ε.
  clear hε0 hε1
  exact finite_tv_bound _ _ (noised_mass c ε n hV Γ) (null_mass c n) (null_pos c hc n hn)
