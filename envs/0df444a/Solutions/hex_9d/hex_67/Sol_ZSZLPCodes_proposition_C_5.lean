-- Prove2me | solution 1 for ZSZLPCodes.proposition_C_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:02:46.779496+00:00
-- url     : https://prove2.me/submissions/d875c780-51ac-40c3-acb9-06de9ac9b77d

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph
import Definitions.hex_8d.hex_30.Def_ZSZLPCodes_TransitionSet

open ZSZLPCodes

namespace P2M_9d67adb8

open SimpleGraph

variable {G : Type*} [Group G]

/-- The vertex sequence of the cycle, indexed by naturals. -/
def F (k : Fin 2) (j s : G) (m : ℕ) : (Fin 2 × G) ⊕ G :=
  if m % 2 = 0 then Sum.inl (k, j⁻¹ * s ^ (m / 2)) else Sum.inr (s ^ (m / 2 + 1))

lemma coeff_eq_one_of_mem {p : GA G} {i : G} (hi : i ∈ p.coeff.support) : p.coeff i = 1 := by
  rw [Finsupp.mem_support_iff] at hi
  revert hi
  generalize p.coeff i = x
  revert x
  decide

lemma tanner_adj (a b : GA G) (k : Fin 2) (g h : G)
    (hk : (![leftReg a, leftReg b] k) g h = 1) :
    (tannerGraph (Hleft a b)).Adj (Sum.inl (k, h)) (Sum.inr g) := by
  simp [tannerGraph, SimpleGraph.fromRel_adj, tannerRel, Hleft, hk]

lemma F_mod (k : Fin 2) (j s : G) (n : ℕ) (hsn : s ^ n = 1) (m : ℕ) :
    F k j s (m % (2 * n)) = F k j s m := by
  have h1 : m % (2 * n) % 2 = m % 2 := Nat.mod_mod_of_dvd m (dvd_mul_right 2 n)
  have h2 : m % (2 * n) / 2 = m / 2 % n := Nat.mod_mul_right_div_self m 2 n
  unfold F
  rw [h1, h2]
  simp only [pow_succ, ← pow_eq_pow_mod _ hsn]

lemma F_adj_succ (a b : GA G) (k : Fin 2) (p : GA G) (hp : ![leftReg a, leftReg b] k = leftReg p)
    (i j : G) (hi : i ∈ p.coeff.support) (hj : j ∈ p.coeff.support) (m : ℕ) :
    (tannerGraph (Hleft a b)).Adj (F k j (i * j⁻¹) m) (F k j (i * j⁻¹) (m + 1)) := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have h1 : (2 * q) % 2 = 0 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    have h3 : (2 * q) / 2 = q := by omega
    have h4 : (2 * q + 1) / 2 = q := by omega
    simp only [F, h1, h2, h3, h4, if_true, one_ne_zero, if_false]
    apply tanner_adj
    rw [hp]
    simp only [leftReg]
    have : (i * j⁻¹) ^ (q + 1) * (j⁻¹ * (i * j⁻¹) ^ q)⁻¹ = i := by
      rw [mul_inv_rev, inv_inv, pow_succ', mul_assoc, mul_inv_cancel_left, inv_mul_cancel_right]
    rw [this]; exact coeff_eq_one_of_mem hi
  · have h1 : (2 * q + 1) % 2 = 1 := by omega
    have h2 : (2 * q + 1 + 1) % 2 = 0 := by omega
    have h3 : (2 * q + 1) / 2 = q := by omega
    have h4 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    simp only [F, h1, h2, h3, h4, if_true, one_ne_zero, if_false]
    apply SimpleGraph.Adj.symm
    apply tanner_adj
    rw [hp]
    simp only [leftReg]
    have : (i * j⁻¹) ^ (q + 1) * (j⁻¹ * (i * j⁻¹) ^ (q + 1))⁻¹ = j := by
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    rw [this]; exact coeff_eq_one_of_mem hj

lemma fin_succ_val {N : ℕ} {u v : Fin N} (h : (v - u).val = 1) : v.val = (u.val + 1) % N := by
  have hu := u.isLt
  have hv := v.isLt
  rcases le_or_gt u v with huv | huv
  · rw [Fin.coe_sub_iff_le.mpr huv] at h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Fin.coe_sub_iff_lt.mpr huv] at h
    have : u.val + 1 = N := by omega
    rw [this, Nat.mod_self]
    omega

theorem cycle_of_pair [Fintype G] (a b : GA G) (k : Fin 2) (p : GA G)
    (hp : ![leftReg a, leftReg b] k = leftReg p)
    (i j : G) (hi : i ∈ p.coeff.support) (hj : j ∈ p.coeff.support) (hij : i ≠ j) :
    ∃ (u : (Fin 2 × G) ⊕ G) (w : (tannerGraph (Hleft a b)).Walk u u),
      w.IsCycle ∧ w.length = 2 * orderOf (i * j⁻¹) := by
  set s := i * j⁻¹ with hs
  have hs1 : s ≠ 1 := by
    intro h; apply hij; rw [hs, mul_inv_eq_one] at h; exact h
  have hpos : 0 < orderOf s := orderOf_pos s
  have hn1 : orderOf s ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  have hN : 2 < 2 * orderOf s := by omega
  rw [← cycleGraph_isContained_iff hN]
  have hsn : s ^ orderOf s = 1 := pow_orderOf_eq_one s
  refine ⟨⟨⟨fun x => F k j s x.val, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rw [cycleGraph_adj'] at hxy
    rcases hxy with h | h
    · have := fin_succ_val h
      rw [this, F_mod k j s _ hsn]
      exact (F_adj_succ a b k p hp i j hi hj y.val).symm
    · have := fin_succ_val h
      rw [this, F_mod k j s _ hsn]
      exact F_adj_succ a b k p hp i j hi hj x.val
  · intro x y hxy
    change F k j s x.val = F k j s y.val at hxy
    have hx := x.isLt
    have hy := y.isLt
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one x.val with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with h2 | h2 <;>
      simp only [F, h1, h2, ↓reduceIte, one_ne_zero, reduceCtorEq] at hxy
    · simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, mul_right_inj] at hxy
      have := pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by omega : x.val / 2 < orderOf s))
        (Set.mem_Iio.mpr (by omega : y.val / 2 < orderOf s)) hxy
      omega
    · simp only [Sum.inr.injEq, pow_succ, mul_left_inj] at hxy
      have := pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by omega : x.val / 2 < orderOf s))
        (Set.mem_Iio.mpr (by omega : y.val / 2 < orderOf s)) hxy
      omega

end P2M_9d67adb8

theorem solution {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : IsTrinomial a) (hb : IsTrinomial b) :
    (∀ s ∈ transitions a b, ∃ (u : (Fin 2 × G) ⊕ G) (p : (tannerGraph (Hleft a b)).Walk u u),
        p.IsCycle ∧ p.length = 2 * orderOf s) ∧
      girth (Hleft a b) ≤ 2 * ⨅ s ∈ transitions a b, (orderOf s : ℕ∞) ∧
      2 * ⨅ s ∈ transitions a b, (orderOf s : ℕ∞) ≤ 2 * ⨆ g : G, (orderOf g : ℕ∞) := by
  have hcyc : ∀ s ∈ transitions a b, ∃ (u : (Fin 2 × G) ⊕ G)
      (p : (tannerGraph (Hleft a b)).Walk u u), p.IsCycle ∧ p.length = 2 * orderOf s := by
    intro s hs
    rcases hs with ⟨i, hi, j, hj, hij, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩
    · exact P2M_9d67adb8.cycle_of_pair a b 0 a rfl i j hi hj hij
    · exact P2M_9d67adb8.cycle_of_pair a b 1 b rfl i j hi hj hij
  have hne : (transitions a b).Nonempty := by
    have : 1 < a.coeff.support.card := by
      unfold IsTrinomial wt at ha; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp this
    exact ⟨i * j⁻¹, Or.inl ⟨i, hi, j, hj, hij, rfl⟩⟩
  obtain ⟨s₀, hs₀, heq⟩ : ∃ s₀ ∈ transitions a b,
      (orderOf s₀ : ℕ∞) = ⨅ s ∈ transitions a b, (orderOf s : ℕ∞) := by
    have := csInf_mem (hne.image (fun s => (orderOf s : ℕ∞)))
    rw [sInf_image] at this
    obtain ⟨s₀, hs₀, h⟩ := this
    exact ⟨s₀, hs₀, h⟩
  refine ⟨hcyc, ?_, ?_⟩
  · rw [← heq]
    obtain ⟨u, p, hp, hlen⟩ := hcyc s₀ hs₀
    have := SimpleGraph.egirth_le_length hp
    unfold girth
    rw [hlen] at this
    simpa using this
  · rw [← heq]
    gcongr
    exact le_iSup (fun g => (orderOf g : ℕ∞)) s₀
