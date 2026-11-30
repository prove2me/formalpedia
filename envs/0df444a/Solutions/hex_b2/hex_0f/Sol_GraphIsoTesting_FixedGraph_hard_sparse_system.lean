-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.hard_sparse_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:18:30.257497+00:00
-- url     : https://prove2.me/submissions/21696bb6-56c5-4886-9205-c94357f1d32e

import Mathlib
import Definitions.hex_85.hex_17.Def_GraphIsoTesting_FixedGraph_BinarySystems
import Theorems.hex_ee.hex_8d.Thm_GraphIsoTesting_FixedGraph_card_equiv_mapsTo_le
import Theorems.hex_af.hex_79.Thm_GraphIsoTesting_FixedGraph_sparse_union_bound_sum

namespace GraphIsoTesting.FixedGraph
namespace SparseCfg

abbrev Row (n : Fin 4 → ℕ) := Σ t : Fin 4, Fin (n t)
abbrev Col (a : Fin 4 → ℕ) := Σ c : Fin 4, Fin (a c)
abbrev Dem (n : Fin 4 → ℕ) (c : Fin 4) := {r : Row n // r.1 ≠ c}
abbrev Slot (a : Fin 4 → ℕ) (c : Fin 4) := Fin (a c) × Fin 6
abbrev Config (a n : Fin 4 → ℕ) := (c : Fin 4) → (Dem n c ≃ Slot a c)

variable {a n : Fin 4 → ℕ}

def mat (σ : Config a n) : Row n → Col a → Bit :=
  fun r col => if h : r.1 ≠ col.1 then (if (σ col.1 ⟨r, h⟩).1 = col.2 then 1 else 0) else 0

lemma mat_ne_zero (σ : Config a n) (r : Row n) (col : Col a) :
    mat σ r col ≠ 0 ↔ ∃ h : r.1 ≠ col.1, (σ col.1 ⟨r, h⟩).1 = col.2 := by
  unfold mat
  constructor
  · intro hne
    by_cases h : r.1 ≠ col.1
    · refine ⟨h, ?_⟩
      rw [dif_pos h] at hne
      by_contra h2
      rw [if_neg h2] at hne; exact hne rfl
    · rw [dif_neg h] at hne; exact absurd rfl hne
  · rintro ⟨h, e⟩
    rw [dif_pos h, if_pos e]; decide

lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma row_weight (σ : Config a n) (r : Row n) :
    (Finset.univ.filter fun col => mat σ r col ≠ 0).card = 3 := by
  have h4 : (Finset.univ.filter fun c : Fin 4 => c ≠ r.1).card = 3 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rw [← h4]
  apply Finset.card_bij (fun col _ => col.1)
  · intro col hcol
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mat_ne_zero] at hcol ⊢
    obtain ⟨h, _⟩ := hcol; exact fun e => h e.symm
  · rintro ⟨c1, i1⟩ h1 ⟨c2, i2⟩ h2 (hc : c1 = c2)
    subst hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mat_ne_zero] at h1 h2
    obtain ⟨h1, e1⟩ := h1; obtain ⟨h2, e2⟩ := h2
    rw [← e1, ← e2]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hc' : r.1 ≠ c := fun e => hc e.symm
    refine ⟨⟨c, (σ c ⟨r, hc'⟩).1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (mat_ne_zero _ _ _).2 ⟨hc', rfl⟩⟩

lemma col_weight (σ : Config a n) (c : Fin 4) (i : Fin (a c)) :
    (Finset.univ.filter fun r => mat σ r ⟨c, i⟩ ≠ 0).card = 6 := by
  have h6 : (Finset.univ.filter fun sl : Slot a c => sl.1 = i).card = 6 := by
    have : (Finset.univ.filter fun sl : Slot a c => sl.1 = i) = {i} ×ˢ Finset.univ := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [this, Finset.card_product]; simp
  rw [← h6]
  symm
  apply Finset.card_nbij (fun sl => ((σ c).symm sl).1)
  · intro sl hsl
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mat_ne_zero] at hsl ⊢
    refine ⟨((σ c).symm sl).2, ?_⟩
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]; exact hsl
  · intro x _ y _ hxy
    exact (σ c).symm.injective (Subtype.ext hxy)
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mat_ne_zero] at hr
    obtain ⟨h, e⟩ := hr
    refine ⟨σ c ⟨r, h⟩, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; exact e
    · simp


variable (a n) in
def BadST (U : Finset (Row n)) (T : Finset (Col a)) : Finset (Config a n) :=
  Fintype.piFinset fun c => Finset.univ.filter fun τ : Dem n c ≃ Slot a c =>
    ∀ d ∈ (Finset.univ.filter fun d : Dem n c => d.1 ∈ U), τ d ∈
      (Finset.univ.filter fun sl : Slot a c => (⟨c, sl.1⟩ : Col a) ∈ T)

lemma card_P_sum (U : Finset (Row n)) :
    ∑ c : Fin 4, (Finset.univ.filter fun d : Dem n c => d.1 ∈ U).card = 3 * U.card := by
  have h1 : ∀ c : Fin 4, (Finset.univ.filter fun d : Dem n c => d.1 ∈ U).card =
      (U.filter fun r => r.1 ≠ c).card := by
    intro c
    apply Finset.card_nbij (fun d => d.1)
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      exact ⟨hd, d.2⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro r hr
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hr
      exact ⟨⟨r, hr.2⟩, by simpa using hr.1, rfl⟩
  simp_rw [h1]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 4))) (t := U) (r := fun c r => r.1 ≠ c)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
  rw [h2]
  have h3 : ∀ r ∈ U, (Finset.univ.filter fun c : Fin 4 => r.1 ≠ c).card = 3 := by
    intro r _
    rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_Q_le (c : Fin 4) (T : Finset (Col a)) :
    (Finset.univ.filter fun sl : Slot a c => (⟨c, sl.1⟩ : Col a) ∈ T).card ≤ 6 * T.card := by
  have : (Finset.univ.filter fun sl : Slot a c => (⟨c, sl.1⟩ : Col a) ∈ T) =
      (Finset.univ.filter fun i : Fin (a c) => (⟨c, i⟩ : Col a) ∈ T) ×ˢ Finset.univ := by
    ext ⟨x, y⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
  apply Finset.card_le_card_of_injOn (fun i => (⟨c, i⟩ : Col a))
  · intro i hi; simpa using hi
  · intro x _ y _ hxy; simpa using hxy

lemma card_B (c : Fin 4) (P : Finset (Dem n c)) (Q : Finset (Slot a c)) (ha : 0 < a c) :
    ((Finset.univ.filter fun τ : Dem n c ≃ Slot a c => ∀ d ∈ P, τ d ∈ Q).card : ℝ) ≤
      ((Q.card : ℝ) / (6 * a c)) ^ P.card * ((6 * a c).factorial : ℝ) := by
  have h := card_equiv_mapsTo_le P Q
  have hc : Fintype.card (Slot a c) = 6 * a c := by simp [mul_comm]
  rw [hc] at h
  have h' : ((Finset.univ.filter fun τ : Dem n c ≃ Slot a c => ∀ d ∈ P, τ d ∈ Q).card : ℝ) *
      ((6 * a c : ℕ) : ℝ) ^ P.card ≤ (Q.card : ℝ) ^ P.card * ((6 * a c).factorial : ℝ) := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < ((6 * a c : ℕ) : ℝ) ^ P.card := by
    apply pow_pos; exact_mod_cast (by omega : 0 < 6 * a c)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by push_cast at hpos ⊢; exact hpos)]
  push_cast at h' ⊢
  linarith

lemma card_BadST (m : ℕ) (hm : 0 < m) (U : Finset (Row n)) (T : Finset (Col a))
    (hDem : ∀ c, Fintype.card (Dem n c) = 6 * a c) (ha : ∀ c, 0 < a c ∧ m ≤ 9 * a c) :
    ((BadST a n U T).card : ℝ) ≤
      (9 * (T.card : ℝ) / m) ^ (3 * U.card) * (Fintype.card (Config a n) : ℝ) := by
  have hconf : Fintype.card (Config a n) = ∏ c : Fin 4, (6 * a c).factorial := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun c _ => ?_
    have e : Dem n c ≃ Slot a c := Fintype.equivOfCardEq (by rw [hDem c]; simp [mul_comm])
    rw [Fintype.card_equiv e, hDem c]
  rw [BadST, Fintype.card_piFinset, hconf, ← card_P_sum U]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intros; positivity
  intro c _
  refine (card_B c _ _ (ha c).1).trans ?_
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have haR : (0 : ℝ) < a c := by exact_mod_cast (ha c).1
  have h9 : (m : ℝ) ≤ 9 * a c := by exact_mod_cast (ha c).2
  have hQ : ((Finset.univ.filter fun sl : Slot a c => (⟨c, sl.1⟩ : Col a) ∈ T).card : ℝ) ≤
      6 * T.card := by exact_mod_cast card_Q_le c T
  have hratio : ((Finset.univ.filter fun sl : Slot a c => (⟨c, sl.1⟩ : Col a) ∈ T).card : ℝ) /
      (6 * a c) ≤ 9 * T.card / m := by
    rw [div_le_div_iff₀ (by positivity) hmR]
    have hT : (0 : ℝ) ≤ T.card := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

lemma bad_mem (σ : Config a n) (U : Finset (Row n)) (_hU : U.Nonempty)
    (hsum : ∑ r ∈ U, mat σ r = 0) (hk : 3 * U.card / 2 ≤ Fintype.card (Col a)) :
    ∃ T : Finset (Col a), T.card = 3 * U.card / 2 ∧ σ ∈ BadST a n U T := by
  set N := Finset.univ.filter fun col : Col a => ∃ r ∈ U, mat σ r col ≠ 0 with hN
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Col a))) (t := U) (r := fun col r => mat σ r col ≠ 0)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  rw [Finset.sum_congr rfl (fun r _ => row_weight σ r), Finset.sum_const, smul_eq_mul] at hdc
  have h2 : ∀ col ∈ N, 2 ≤ (U.filter fun r => mat σ r col ≠ 0).card := by
    intro col hcol
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
    obtain ⟨r, hr, hne⟩ := hcol
    have e : (∑ r ∈ U, mat σ r) col = 0 := by rw [hsum]; rfl
    rw [Finset.sum_apply, ← Finset.sum_filter_ne_zero] at e
    have e2 : ∑ x ∈ U.filter (fun r => mat σ r col ≠ 0), mat σ x col =
        ∑ x ∈ U.filter (fun r => mat σ r col ≠ 0), (1 : Bit) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      rcases bit_cases (mat σ x col) with h | h
      · exact absurd h hx.2
      · exact h
    rw [e2, ← Finset.cast_card, ZMod.natCast_eq_zero_iff] at e
    have hpos : 0 < (U.filter fun r => mat σ r col ≠ 0).card :=
      Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hne⟩⟩
    obtain ⟨q, hq⟩ := e
    omega
  have hN2 : 2 * N.card ≤ 3 * U.card := by
    calc 2 * N.card = ∑ col ∈ N, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ col ∈ N, (U.filter fun r => mat σ r col ≠ 0).card := Finset.sum_le_sum h2
      _ ≤ ∑ col, (U.filter fun r => mat σ r col ≠ 0).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = 3 * U.card := by rw [hdc, mul_comm]
  obtain ⟨T, hNT, hT⟩ := Finset.exists_superset_card_eq (s := N) (n := 3 * U.card / 2)
    (by omega) hk
  refine ⟨T, hT, ?_⟩
  rw [BadST, Fintype.mem_piFinset]
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨r, h⟩ hr
  apply hNT
  simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨r, hr, (mat_ne_zero _ _ _).2 ⟨h, rfl⟩⟩


theorem exists_good (m : ℕ) (δ : ℝ) (_hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hm : 0 < m)
    (hRow : Fintype.card (Row n) = m) (hCol : 2 * Fintype.card (Col a) = m)
    (hDem : ∀ c, Fintype.card (Dem n c) = 6 * a c) (ha : ∀ c, 0 < a c ∧ m ≤ 9 * a c)
    (hsum : ∑ s ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊,
        ((m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
          (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s)) < 1) :
    ∃ σ : Config a n, ∀ U : Finset (Row n), U.Nonempty → (U.card : ℝ) ≤ δ * m →
      ∑ r ∈ U, mat σ r ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hne : Nonempty (Config a n) :=
    ⟨fun c => Fintype.equivOfCardEq (by rw [hDem c]; simp [mul_comm])⟩
  have hpos : 0 < Fintype.card (Config a n) := Fintype.card_pos
  have hsub : (Finset.univ : Finset (Config a n)) ⊆
      (Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊).biUnion fun s =>
        (Finset.powersetCard s (Finset.univ : Finset (Row n))).biUnion fun U =>
          (Finset.powersetCard (3 * s / 2) (Finset.univ : Finset (Col a))).biUnion fun T =>
            BadST a n U T := by
    intro σ _
    obtain ⟨U, hU, hUc, hUs⟩ := hcon σ
    have hc4 : U.card * 4 ≤ m := by
      have : (U.card : ℝ) * 4 ≤ m := by nlinarith
      exact_mod_cast this
    obtain ⟨T, hT, hσ⟩ := bad_mem σ U hU hUs (by omega)
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    refine ⟨U.card, ⟨Finset.card_pos.2 hU, Nat.le_floor hUc⟩, U, ⟨Finset.subset_univ _, rfl⟩,
      T, ⟨Finset.subset_univ _, hT⟩, hσ⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ] at hcard
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcR : (Fintype.card (Config a n) : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊,
        ((m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
          (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s)) * Fintype.card (Config a n) := by
    refine (Nat.cast_le.2 hcard).trans ?_
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    apply Finset.sum_le_sum
    intro s _
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    calc ∑ U ∈ Finset.powersetCard s (Finset.univ : Finset (Row n)),
          ((((Finset.powersetCard (3 * s / 2) (Finset.univ : Finset (Col a))).biUnion
            fun T => BadST a n U T).card : ℕ) : ℝ)
        ≤ ∑ U ∈ Finset.powersetCard s (Finset.univ : Finset (Row n)),
            ∑ T ∈ Finset.powersetCard (3 * s / 2) (Finset.univ : Finset (Col a)),
              (9 * ((3 * s / 2 : ℕ) : ℝ) / m) ^ (3 * s) * (Fintype.card (Config a n) : ℝ) := by
          apply Finset.sum_le_sum
          intro U hU
          refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
          push_cast
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_powersetCard] at hU hT
          have := card_BadST m hm U T hDem ha
          rw [hU.2, hT.2] at this
          exact this
      _ = (m.choose s : ℝ) * ((Fintype.card (Col a)).choose (3 * s / 2) : ℝ) *
            ((9 * ((3 * s / 2 : ℕ) : ℝ) / m) ^ (3 * s) * (Fintype.card (Config a n) : ℝ)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, hRow]
          simp only [nsmul_eq_mul]; ring
      _ ≤ (m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
            ((9 * ((3 * s / 2 : ℕ) : ℝ) / m) ^ (3 * s) * (Fintype.card (Config a n) : ℝ)) := by
          gcongr
          omega
      _ = _ := by ring
  rw [← Finset.sum_mul] at hcR
  have hp : (0 : ℝ) < Fintype.card (Config a n) := by exact_mod_cast hpos
  nlinarith

end SparseCfg
end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph GraphIsoTesting.FixedGraph.SparseCfg in
theorem solution :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Even m →
      ∃ A : BinaryMatrix m (m / 2), Sparse36 A ∧
        IndependentRowsUpTo A (δ * (m : ℝ)) := by
  obtain ⟨δ, hδ, hδ4, M, hM⟩ := sparse_union_bound_sum
  refine ⟨δ, hδ, max M 54, ?_⟩
  intro m hm hev
  obtain ⟨k, hk⟩ := hev
  have hkm : m / 2 = k := by omega
  have hk27 : 27 ≤ k := by omega
  set a : Fin 4 → ℕ := fun c => (k + c.val) / 4 with ha_def
  set n : Fin 4 → ℕ := fun c => m - 6 * a c with hn_def
  have hRow : Fintype.card (Row n) = m := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_four, hn_def, ha_def,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [this]; omega
  have hCol : 2 * Fintype.card (Col a) = m := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_four, ha_def,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [this]; omega
  have ha : ∀ c, 0 < a c ∧ m ≤ 9 * a c := by
    intro c; have := c.isLt; simp only [ha_def]; omega
  have hDem : ∀ c, Fintype.card (Dem n c) = 6 * a c := by
    intro c
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun r : Row n => r.1 ≠ c) =
        (Finset.univ.filter fun t : Fin 4 => t ≠ c).sigma fun t => Finset.univ := by
      ext ⟨t, i⟩; simp
    rw [this, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.filter_ne', ← Nat.add_right_cancel_iff (n := n c),
      Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    have h1 : ∑ t : Fin 4, n t = m := by
      rw [← hRow]; simp [Fintype.card_sigma]
    rw [h1]
    have := ha c
    have h6 : 6 * a c ≤ m := by have := c.isLt; simp only [ha_def]; omega
    simp only [hn_def]; omega
  have hm0 : 0 < m := by omega
  obtain ⟨σ, hσ⟩ := exists_good m δ hδ hδ4 hm0 hRow hCol hDem ha (hM m (le_of_max_le_left hm))
  have hCol' : Fintype.card (Col a) = m / 2 := by omega
  let eR : Fin m ≃ Row n := (Fintype.equivFinOfCardEq hRow).symm
  let eC : Fin (m / 2) ≃ Col a := (Fintype.equivFinOfCardEq hCol').symm
  refine ⟨fun j i => mat σ (eR j) (eC i), ?_, ?_⟩
  · unfold Sparse36
    constructor
    · intro j
      rw [← row_weight σ (eR j)]
      exact Finset.card_equiv eC (by simp)
    · intro i
      rcases hci : eC i with ⟨c, i'⟩
      rw [← col_weight σ c i']
      refine Finset.card_equiv eR (fun j => ?_)
      simp [hci]
  · intro S hS
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set U : Finset S := Finset.univ.filter fun i => g i ≠ 0 with hU
    set f : S ↪ Row n := ⟨fun i => eR i.1, eR.injective.comp Subtype.val_injective⟩ with hf
    set U' := U.map f with hU'
    have hjU : j ∈ U := by rw [hU, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩
    have hU'ne : U'.Nonempty := ⟨f j, Finset.mem_map_of_mem f hjU⟩
    have hU'c : (U'.card : ℝ) ≤ δ * m := by
      have : U'.card ≤ S.card := by
        rw [hU', Finset.card_map]
        exact (Finset.card_le_univ U).trans (by simp)
      exact (Nat.cast_le.2 this).trans hS
    apply hσ U' hU'ne hU'c
    funext col
    have h1 : ∑ i : S, g i * mat σ (eR i.1) col = 0 := by
      have := congrFun hg (eC.symm col)
      simpa [Finset.sum_apply] using this
    rw [hU', Finset.sum_map]
    simp only [Finset.sum_apply, Pi.zero_apply]
    rw [hU, Finset.sum_filter]
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro i _
    rcases bit_cases (g i) with h | h <;> simp [h, hf]
