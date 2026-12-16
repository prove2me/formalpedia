-- Prove2me | solution 1 for Romero2026Rel.lemma_hand
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:25:52.367508+00:00
-- url     : https://prove2.me/submissions/e880d52a-3620-435b-8dce-39162a7a4285

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution (n m : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n m) :
    (2 * m - n : ℤ) ≤ numShocks2 G ∧
      ((numShocks2 G : ℤ) = 2 * m - n ↔ ∀ v, deg G v = 1 ∨ deg G v = 2) := by
  classical
  have hdeg' : ∀ v, deg G v = G.degree v := by
    intro v
    rw [← G.card_neighborSet_eq_degree, deg, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hN : numShocks2 G = ∑ v, (deg G v).choose 2 := by
    have mi : ∀ v e, e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := fun v e => by
      rw [SimpleGraph.mem_incidenceFinset]; rfl
    have hdeg : ∀ v, deg G v = (G.incidenceFinset v).card := by
      intro v
      rw [G.card_incidenceFinset_eq_degree, ← G.card_neighborSet_eq_degree, deg, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hset : shocks2 G = Finset.univ.biUnion (fun v => (G.incidenceFinset v).powersetCard 2) := by
      ext S
      simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · rintro ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
        refine ⟨v, ?_, Finset.card_pair hef⟩
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mi]
        rcases hx with rfl | rfl
        · exact ⟨he, hve⟩
        · exact ⟨hf, hvf⟩
      · rintro ⟨v, hsub, hcard⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
        have hx := (mi _ _).1 (hsub (Finset.mem_insert_self x {y}))
        have hy := (mi _ _).1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        exact ⟨x, y, hx.1, hy.1, hxy, ⟨v, hx.2, hy.2⟩, rfl⟩
    unfold numShocks2
    rw [hset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_powersetCard, hdeg]
    · intro v _ w _ hvw
      refine Finset.disjoint_left.2 fun S h1 h2 => ?_
      rw [Finset.mem_powersetCard] at h1 h2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h1.2
      have hx1 := (mi _ _).1 (h1.1 (Finset.mem_insert_self x {y}))
      have hy1 := (mi _ _).1 (h1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      have hx2 := (mi _ _).1 (h2.1 (Finset.mem_insert_self x {y}))
      have hy2 := (mi _ _).1 (h2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      have ex := (Sym2.mem_and_mem_iff hvw).1 ⟨hx1.2, hx2.2⟩
      have ey := (Sym2.mem_and_mem_iff hvw).1 ⟨hy1.2, hy2.2⟩
      exact hxy (ex.trans ey.symm)
  have h2 : ∀ d : ℕ, 2 * ((d.choose 2 : ℕ) : ℤ) = (d:ℤ) * ((d:ℤ) - 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have e : (d + 1).choose 2 = d + d.choose 2 := by
        have := Nat.choose_succ_succ' d 1; simpa using this
      rw [e]; push_cast; linarith
  have hE : G.edgeFinset.card = m := by
    rw [← hG.2, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hs1 : (∑ v, (deg G v : ℤ)) = 2 * (m:ℤ) := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [hE] at this
    simp only [hdeg']; exact_mod_cast this
  have hsum : (numShocks2 G : ℤ) - (2 * m - n) = ∑ v, (((deg G v).choose 2 : ℕ) - (deg G v : ℤ) + 1) := by
    rw [hN]; push_cast
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have tnn : ∀ d : ℕ, 0 ≤ ((d.choose 2 : ℕ) : ℤ) - d + 1 := by
    intro d; have := h2 d
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d <;> simp_all
    · have : (2:ℤ) ≤ d := by exact_mod_cast h
      nlinarith
  have teq : ∀ d : ℕ, ((d.choose 2 : ℕ) : ℤ) - d + 1 = 0 ↔ d = 1 ∨ d = 2 := by
    intro d; have := h2 d
    constructor
    · intro h0
      have hm : ((d:ℤ) - 1) * ((d:ℤ) - 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 hm with h | h
      · left; omega
      · right; omega
    · rintro (rfl | rfl) <;> norm_num [Nat.choose_two_right]
  constructor
  · have := Finset.sum_nonneg (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => tnn (deg G v))
    linarith [hsum]
  · rw [← sub_eq_zero, hsum, Finset.sum_eq_zero_iff_of_nonneg (fun v _ => tnn _)]
    simp only [Finset.mem_univ, true_implies, teq]

end Romero2026Rel

