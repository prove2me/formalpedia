-- Prove2me | solution 1 for QaryBPQM.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T15:01:03.444958+00:00
-- url     : https://prove2.me/submissions/dd709e17-8cfb-46af-b029-17eef7e660af

import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

/- Solution for QaryBPQM.lemma_18 (Mandal, Pfister, arXiv:2601.21330v1). Root-of-unity lemmas reused from our accepted
   batch-19 proof of lemma_5 and batch-E proof of lemma_6 (Apache 2.0). -/

namespace QaryBPQM
open Finset

lemma qb_rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma qb_prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma qb_rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [qb_rou_eq, qb_rou_eq, qb_rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (qb_prim q).pow_eq_one).symm

lemma qb_rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [qb_rou_eq, ZMod.val_zero, pow_zero]

lemma qb_rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [qb_rou_eq]
  intro h
  have hdvd := (qb_prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [qb_rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, qb_rou_add]

lemma qb_sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [qb_rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact qb_rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this




open QaryBPQM Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

lemma qb_rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← qb_rou_add, add_neg_cancel, qb_rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

theorem qb_lemma_18 {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) :
    ∑ u : ZMod q, ∑ u' : ZMod q, ‖⟪ψ u, ψ u'⟫_ℂ‖ ^ 2 = ∑ u : ZMod q, lam u ^ 2 := by
  set g : ZMod q → ℂ := fun j => gram ψ 0 j with hg
  have hcirc : ∀ u u', ⟪ψ u, ψ u'⟫_ℂ = g (u' - u) := fun u u' => hψ.2 u u'
  -- left side
  have hL : ∑ u : ZMod q, ∑ u' : ZMod q, ‖⟪ψ u, ψ u'⟫_ℂ‖ ^ 2 = q * ∑ j, ‖g j‖ ^ 2 := by
    simp only [hcirc]
    have : ∀ u : ZMod q, ∑ u' : ZMod q, ‖g (u' - u)‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 := fun u =>
      Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
    simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  -- right side, in ℂ
  have hR : ((∑ u : ZMod q, lam u ^ 2 : ℝ) : ℂ) = (q : ℂ) * ∑ j, g j * conj (g j) := by
    have hl : ∀ m, ((lam m : ℝ) : ℂ) = ∑ j, g j * rou q (j * m) := hlam
    have hsq : ∀ m, (((lam m) ^ 2 : ℝ) : ℂ) = ((lam m : ℝ) : ℂ) * conj ((lam m : ℝ) : ℂ) := by
      intro m; rw [Complex.conj_ofReal]; push_cast; ring
    rw [Complex.ofReal_sum]
    simp only [hsq, hl, map_sum, map_mul, qb_rou_conj, Finset.sum_mul, Finset.mul_sum]
    have hkey : ∀ j k : ZMod q, ∑ m : ZMod q, g j * rou q (j * m) * (conj (g k) * rou q (-(k * m)))
        = if j = k then (q : ℂ) * (g j * conj (g k)) else 0 := by
      intro j k
      have : ∀ m : ZMod q, g j * rou q (j * m) * (conj (g k) * rou q (-(k * m)))
          = (g j * conj (g k)) * rou q ((j - k) * m) := by
        intro m; rw [show (j - k) * m = j * m + -(k * m) by ring, qb_rou_add]; ring
      simp only [this, ← Finset.mul_sum, qb_sum_rou, sub_eq_zero]
      split_ifs <;> ring
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [hkey, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Complex.ofReal_injective
  rw [hR, hL]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

end QaryBPQM

open scoped InnerProductSpace in
theorem solution {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : QaryBPQM.IsSymPSC ψ)
    (hlam : QaryBPQM.HasEigenList ψ lam) :
    ∑ u : ZMod q, ∑ u' : ZMod q, ‖⟪ψ u, ψ u'⟫_ℂ‖ ^ 2 = ∑ u : ZMod q, lam u ^ 2 :=
  QaryBPQM.qb_lemma_18 ψ lam hψ hlam
