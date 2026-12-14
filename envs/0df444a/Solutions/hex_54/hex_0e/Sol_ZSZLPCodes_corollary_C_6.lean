-- Prove2me | solution 1 for ZSZLPCodes.corollary_C_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:17:37.195125+00:00
-- url     : https://prove2.me/submissions/ef93a221-7e1d-44f2-9ea1-2415569d94b6

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph
import Definitions.hex_fe.hex_80.Def_ZSZLPCodes_ZSZGroup

open ZSZLPCodes

namespace P2M_540e50c1


lemma act_gen (ℓ₁ : ℕ) (n : Multiplicative (ZMod ℓ₁)) :
    zszAction ℓ₁ 2 ((ℓ₁ : ℤ) - 1) (dihedral_twist ℓ₁) (Multiplicative.ofAdd 1) n = n⁻¹ := by
  simp only [zszAction, scaleHom, scaleAut, twistHom, twistUnit, MonoidHom.coe_comp,
    MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [← Int.cast_one (R := ZMod 2), ZMod.lift_coe]
  simp

lemma two_cases (r : Multiplicative (ZMod 2)) : r = 1 ∨ r = Multiplicative.ofAdd 1 := by
  revert r; decide

lemma act_ne (ℓ₁ : ℕ) (r : Multiplicative (ZMod 2)) (hr : r ≠ 1) (n : Multiplicative (ZMod ℓ₁)) :
    zszAction ℓ₁ 2 ((ℓ₁ : ℤ) - 1) (dihedral_twist ℓ₁) r n = n⁻¹ := by
  rcases two_cases r with h | h
  · exact absurd h hr
  · rw [h, act_gen]

lemma comm_of (ℓ₁ : ℕ) (x y : DihedralZSZ ℓ₁) (hx : x.right = 1) (hy : y.right = 1) :
    x * y = y * x := by
  ext
  · simp [hx, hy, mul_comm]
  · simp [hx, hy]

lemma sq_of (ℓ₁ : ℕ) (x : DihedralZSZ ℓ₁) (hx : x.right ≠ 1) : x * x = 1 := by
  ext
  · simp [act_ne ℓ₁ _ hx]
  · rcases two_cases x.right with h | h
    · exact absurd h hx
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right, h]
      decide



variable {m n : Type*}

lemma adj_lr (H : Matrix m n (ZMod 2)) (v : n) (c : m) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v = 1 := by
  simp [tannerGraph, SimpleGraph.fromRel_adj, tannerRel]

lemma adj_rl (H : Matrix m n (ZMod 2)) (v : n) (c : m) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v = 1 := by
  simp [tannerGraph, SimpleGraph.fromRel_adj, tannerRel]

lemma adj_side (H : Matrix m n (ZMod 2)) {u v : n ⊕ m} (h : (tannerGraph H).Adj u v) :
    u.isLeft = !v.isLeft := by
  rcases u with u | u <;> rcases v with v | v <;>
    simp_all [tannerGraph, SimpleGraph.fromRel_adj, tannerRel]

lemma walk_parity (H : Matrix m n (ZMod 2)) {u v : n ⊕ m} (w : (tannerGraph H).Walk u v) :
    Even w.length ↔ u.isLeft = v.isLeft := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, adj_side H h]
    cases Sum.isLeft b <;> cases Sum.isLeft c <;> simp

lemma four_le_girth (H : Matrix m n (ZMod 2)) : 4 ≤ girth H := by
  unfold girth
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.isCircuit.three_le_length
  have he : Even w.length := (walk_parity H w).mpr rfl
  have : 4 ≤ w.length := by rcases he with ⟨k, hk⟩; omega
  exact_mod_cast this

lemma girth_le_four {G : Type*} [Group G] (H : Matrix G (Fin 2 × G) (ZMod 2)) (i : Fin 2)
    (P : GA G) (hH : ∀ g h, H g (i, h) = P.coeff (g * h⁻¹)) (p q : G) (hp : P.coeff p = 1)
    (hq : P.coeff q = 1) (hpq : p ≠ q) (hinv : p * q⁻¹ * (p * q⁻¹) = 1) : girth H ≤ 4 := by
  have e1 : p * q⁻¹ = q * p⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left hinv, mul_inv_rev, inv_inv]
  have e2 : q * (q⁻¹ * p)⁻¹ = p := by
    rw [mul_inv_rev, inv_inv, ← mul_assoc, ← e1, mul_assoc, inv_mul_cancel, mul_one]
  have e3 : p * (q⁻¹ * p)⁻¹ = q := by group
  have hne : q⁻¹ * p ≠ 1 := by
    intro h; apply hpq; rw [inv_mul_eq_one] at h; exact h.symm
  have h1 : (tannerGraph H).Adj (Sum.inl (i, 1)) (Sum.inr p) := by
    rw [adj_lr, hH]; simpa using hp
  have h2 : (tannerGraph H).Adj (Sum.inr p) (Sum.inl (i, q⁻¹ * p)) := by
    rw [adj_rl, hH, e3]; exact hq
  have h3 : (tannerGraph H).Adj (Sum.inl (i, q⁻¹ * p)) (Sum.inr q) := by
    rw [adj_lr, hH, e2]; exact hp
  have h4 : (tannerGraph H).Adj (Sum.inr q) (Sum.inl (i, 1)) := by
    rw [adj_rl, hH]; simpa using hq
  let w : (tannerGraph H).Walk (Sum.inl (i, 1)) (Sum.inl (i, 1)) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hw : w.IsCycle := by
    simp only [w, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil]
    simp [hpq, hne, Ne.symm hne, Ne.symm hpq]
  calc girth H ≤ w.length := SimpleGraph.egirth_le_length hw
    _ = 4 := rfl



lemma comm_of_supp {G : Type*} [Group G] (A B : GA G)
    (h : ∀ x ∈ A.coeff.support, ∀ y ∈ B.coeff.support, x * y = y * x) : A * B = B * A := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul, Finsupp.sum_comm]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  beta_reduce
  rw [h x hx y hy, mul_comm (A.coeff x)]

lemma coeff_mul_fintype {G : Type*} [Group G] [Fintype G] (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h; simp

lemma mulVec_blockVec {G : Type*} [Group G] [Fintype G] (a b c d : GA G) (g : G) :
    (Hleft a b).mulVec (blockVec ![c, d]) g = (a * c).coeff g + (b * d).coeff g := by
  rw [coeff_mul_fintype, coeff_mul_fintype]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

lemma coeff_sandwich {G : Type*} [Group G] (b : GA G) (s t h : G) :
    (MonoidAlgebra.single s⁻¹ (1 : ZMod 2) * b * MonoidAlgebra.single t⁻¹ 1).coeff h =
      b.coeff (s * (h * t)) := by
  rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply]
  simp

lemma add_self_zero {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  have : ∀ z : ZMod 2, z + z = 0 := by decide
  simpa using this (x.coeff g)

end P2M_540e50c1

open P2M_540e50c1 in
theorem solution (ℓ₁ : ℕ) [NeZero ℓ₁] (a b : GA (DihedralZSZ ℓ₁))
    (ha : 2 ≤ wt a) (hb : 2 ≤ wt b) :
    girth (Hleft a b) = 4 ∨ codeDistance (Hleft a b) ≤ ((wt a + wt b : ℕ) : ℕ∞) := by
  have hsa : a.coeff.support.Nonempty := by
    rw [← Finset.card_pos]; unfold wt at ha; omega
  have htb : b.coeff.support.Nonempty := by
    rw [← Finset.card_pos]; unfold wt at hb; omega
  obtain ⟨s, hs⟩ := hsa
  obtain ⟨t, ht⟩ := htb
  have one_of_ne : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hHa : ∀ g h, Hleft a b g (0, h) = a.coeff (g * h⁻¹) := fun g h => rfl
  have hHb : ∀ g h, Hleft a b g (1, h) = b.coeff (g * h⁻¹) := fun g h => rfl
  by_cases hA : ∃ s' ∈ a.coeff.support, s'.right ≠ s.right
  · left
    obtain ⟨s', hs', hne⟩ := hA
    refine le_antisymm ?_ (four_le_girth _)
    apply girth_le_four (Hleft a b) 0 a hHa s' s
    · exact one_of_ne _ (Finsupp.mem_support_iff.mp hs')
    · exact one_of_ne _ (Finsupp.mem_support_iff.mp hs)
    · intro h; exact hne (h ▸ rfl)
    · apply sq_of
      simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      intro h; exact hne (mul_inv_eq_one.mp h)
  by_cases hB : ∃ t' ∈ b.coeff.support, t'.right ≠ t.right
  · left
    obtain ⟨t', ht', hne⟩ := hB
    refine le_antisymm ?_ (four_le_girth _)
    apply girth_le_four (Hleft a b) 1 b hHb t' t
    · exact one_of_ne _ (Finsupp.mem_support_iff.mp ht')
    · exact one_of_ne _ (Finsupp.mem_support_iff.mp ht)
    · intro h; exact hne (h ▸ rfl)
    · apply sq_of
      simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      intro h; exact hne (mul_inv_eq_one.mp h)
  right
  push Not at hA hB
  set c := MonoidAlgebra.single s⁻¹ (1 : ZMod 2) * b * MonoidAlgebra.single t⁻¹ 1 with hc
  set d := MonoidAlgebra.single t⁻¹ (1 : ZMod 2) * a * MonoidAlgebra.single s⁻¹ 1 with hd
  set A := a * MonoidAlgebra.single s⁻¹ (1 : ZMod 2) with hAdef
  set B := b * MonoidAlgebra.single t⁻¹ (1 : ZMod 2) with hBdef
  have hAN : ∀ x ∈ A.coeff.support, x.right = 1 := by
    intro x hx
    rw [Finsupp.mem_support_iff, hAdef, MonoidAlgebra.coeff_mul_single_apply, inv_inv,
      mul_one] at hx
    have := hA (x * s) (Finsupp.mem_support_iff.mpr hx)
    simpa using this
  have hBN : ∀ y ∈ B.coeff.support, y.right = 1 := by
    intro y hy
    rw [Finsupp.mem_support_iff, hBdef, MonoidAlgebra.coeff_mul_single_apply, inv_inv,
      mul_one] at hy
    have := hB (y * t) (Finsupp.mem_support_iff.mpr hy)
    simpa using this
  have hAB : A * B = B * A :=
    comm_of_supp A B (fun x hx y hy => comm_of ℓ₁ x y (hAN x hx) (hBN y hy))
  have hsum : a * c + b * d = 0 := by
    have e1 : a * c = A * B := by simp only [hc, hAdef, hBdef, mul_assoc]
    have e2 : b * d = B * A := by simp only [hd, hAdef, hBdef, mul_assoc]
    rw [e1, e2, hAB, add_self_zero]
  set v := blockVec ![c, d] with hv
  have hHv : (Hleft a b).mulVec v = 0 := by
    funext g
    rw [hv, mulVec_blockVec, ← Finsupp.add_apply, ← MonoidAlgebra.coeff_add, hsum]
    rfl
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h (0, s⁻¹)
    simp only [hv, blockVec, Matrix.cons_val_zero, hc, coeff_sandwich] at this
    rw [show s * (s⁻¹ * t) = t by group] at this
    exact Finsupp.mem_support_iff.mp ht this
  have hnorm : hammingNorm v ≤ wt a + wt b := by
    unfold hammingNorm wt
    calc (Finset.univ.filter fun p => v p ≠ 0).card
        ≤ ((b.coeff.support.image fun k => ((0 : Fin 2), s⁻¹ * k * t⁻¹)) ∪
           (a.coeff.support.image fun k => ((1 : Fin 2), t⁻¹ * k * s⁻¹))).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rcases p with ⟨i, h⟩
          fin_cases i
          · have hp2 : b.coeff (s * (h * t)) ≠ 0 := by
              simpa [hv, blockVec, hc, coeff_sandwich] using hp.2
            apply Finset.mem_union_left
            rw [Finset.mem_image]
            exact ⟨s * (h * t), Finsupp.mem_support_iff.mpr hp2, by simp [mul_assoc]⟩
          · have hp2 : a.coeff (t * (h * s)) ≠ 0 := by
              simpa [hv, blockVec, hd, coeff_sandwich] using hp.2
            apply Finset.mem_union_right
            rw [Finset.mem_image]
            exact ⟨t * (h * s), Finsupp.mem_support_iff.mpr hp2, by simp [mul_assoc]⟩
      _ ≤ (b.coeff.support.image fun k => ((0 : Fin 2), s⁻¹ * k * t⁻¹)).card +
          (a.coeff.support.image fun k => ((1 : Fin 2), t⁻¹ * k * s⁻¹)).card :=
          Finset.card_union_le _ _
      _ ≤ b.coeff.support.card + a.coeff.support.card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = a.coeff.support.card + b.coeff.support.card := add_comm _ _
  calc codeDistance (Hleft a b) ≤ (hammingNorm v : ℕ∞) := by
        unfold codeDistance
        exact le_trans (iInf_le _ v) (le_trans (iInf_le _ hHv) (iInf_le _ hv0))
    _ ≤ ((wt a + wt b : ℕ) : ℕ∞) := by exact_mod_cast hnorm
