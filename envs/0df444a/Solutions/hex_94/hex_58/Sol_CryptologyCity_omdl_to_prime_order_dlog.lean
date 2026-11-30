-- Prove2me | solution 1 for CryptologyCity.omdl_to_prime_order_dlog
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:05:37.892112+00:00
-- url     : https://prove2.me/submissions/111e3f83-fe19-4b9d-87a5-d2580b531596

import Mathlib
import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames

set_option autoImplicit false
open CryptologyCity
open scoped ENNReal

lemma omdl_run_queryAll {Q R α : Type*} (O : Q → R) :
    ∀ (n : ℕ) (qs : Fin n → Q) (k : (Fin n → R) → α),
      (QueryTree.queryAll n qs k).run O = (k (fun i => O (qs i)), n) := by
  intro n
  induction n with
  | zero =>
    intro qs k
    simp only [QueryTree.queryAll, QueryTree.run]
    congr 2; funext i; exact i.elim0
  | succ n ih =>
    intro qs k
    simp only [QueryTree.queryAll, QueryTree.run, ih]
    simp only [Prod.map, id]
    congr 2
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma omdl_dlogOf {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) : dlogOf g p (g ^ x.val) = x := by
  have hex : ∃ z : ZMod p, g ^ z.val = g ^ x.val := ⟨x, rfl⟩
  unfold dlogOf
  rw [dif_pos hex]
  have h := hex.choose_spec
  rw [pow_eq_pow_iff_modEq, hg.orderOf_eq] at h
  apply ZMod.val_injective
  have := h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at this

theorem solution {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (ℓ : ℕ) (A : DLogAdversary G p) :
    omdlAdv g p ℓ (omdlOfDLog ℓ A) = dlogAdv g p A := by
  set F : ZMod p → ℝ≥0∞ := fun x =>
    ((A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x))) true with hF
  have hlc : ∀ (x' : ZMod p) (xs : Fin (ℓ + 1) → ZMod p),
      (Fin.lastCases x' (fun i => xs i.castSucc) = xs) ↔ x' = xs (Fin.last ℓ) := by
    intro x' xs
    constructor
    · intro h; have := congrFun h (Fin.last ℓ); simpa using this
    · intro h; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h]
  have hL : omdlAdv g p ℓ (omdlOfDLog ℓ A) =
      ∑ xs : Fin (ℓ + 1) → ZMod p, (PMF.uniformOfFintype _ xs) * F (xs (Fin.last ℓ)) := by
    unfold omdlAdv omdlGame omdlOfDLog
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun xs _ => ?_
    congr 1
    rw [PMF.bind_map, hF]
    simp only [Function.comp_def, omdl_run_queryAll, omdl_dlogOf g p hg, le_refl, true_and, hlc]
  have hR : dlogAdv g p A = ∑ x : ZMod p, (PMF.uniformOfFintype _ x) * F x := by
    unfold dlogAdv dlogGame
    rw [PMF.bind_apply, tsum_fintype]
  rw [hL, hR, ← (Fin.snocEquiv (fun _ => ZMod p)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, PMF.uniformOfFintype_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_pi,
    ZMod.card, Fintype.card_fin]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  congr 1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpt : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  push_cast
  rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hp0)) (Or.inl (ENNReal.pow_ne_top hpt)),
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hp0) (ENNReal.pow_ne_top hpt), one_mul]
