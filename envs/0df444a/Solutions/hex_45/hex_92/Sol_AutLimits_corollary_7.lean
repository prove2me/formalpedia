-- Prove2me | solution 1 for AutLimits.corollary_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:58:07.197982+00:00
-- url     : https://prove2.me/submissions/db26998f-9a6d-43b8-bf94-083540a1307c

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials
import Theorems.hex_72.hex_ee.Thm_AutLimits_lemma_18

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise Polynomial

namespace AC7

open AutLimits

/-- Irreducible factors of `Φ_p` over `𝔽₂` are self-reciprocal when `ord_p(2)` is even. -/
lemma self_recip (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hord2 : Even (ord2 p))
    (f : (ZMod 2)[X]) (hf : Irreducible f) (hdvd : f ∣ cyclotomic p (ZMod 2)) :
    f.reverse = f := by
  classical
  haveI := Fact.mk hf
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd' : f ∣ X ^ p - 1 := dvd_trans hdvd (cyclotomic.dvd_X_pow_sub_one p (ZMod 2))
  have hζf : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hζp : (AdjoinRoot.root f) ^ p = 1 := by
    obtain ⟨q, hq⟩ := hdvd'
    have := congrArg (aeval (AdjoinRoot.root f)) hq
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hζf, zero_mul] at this
    exact sub_eq_zero.mp this
  have hζ0 : (AdjoinRoot.root f) ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hζp; exact zero_ne_one hζp
  have hfrob : ∀ m : ℕ, aeval ((AdjoinRoot.root f) ^ (2 ^ m)) f = 0 := by
    intro m
    induction m with
    | zero => simpa using hζf
    | succ m ih =>
      rw [pow_succ, pow_mul, ← expand_aeval, ZMod.expand_card, map_pow, ih, zero_pow two_ne_zero]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨e, he⟩ := hord2
  have hpos : 0 < orderOf (2 : ZMod p) := by
    apply orderOf_pos_iff.mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne⟩
  unfold ord2 at he
  have he0 : 0 < e := by omega
  have hel : e < orderOf (2 : ZMod p) := by omega
  have h2e : (2 : ZMod p) ^ e = -1 := by
    have hsq : ((2 : ZMod p) ^ e) * (2 ^ e) = 1 := by
      rw [← pow_add, ← he]; exact pow_orderOf_eq_one 2
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h (pow_ne_one_of_lt_orderOf he0.ne' hel)
    · exact h
  have hpdvd : p ∣ 2 ^ e + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]; ring
  have hζinv : (AdjoinRoot.root f) ^ (2 ^ e) = (AdjoinRoot.root f)⁻¹ := by
    obtain ⟨t, ht⟩ := hpdvd
    have h1 : (AdjoinRoot.root f) ^ (2 ^ e + 1) = 1 := by rw [ht, pow_mul, hζp, one_pow]
    rw [pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hfinv : aeval (AdjoinRoot.root f)⁻¹ f = 0 := by rw [← hζinv]; exact hfrob e
  have hrev : aeval (AdjoinRoot.root f) f.reverse = 0 := by
    haveI : Invertible (AdjoinRoot.root f)⁻¹ := invertibleOfNonzero (inv_ne_zero hζ0)
    have h1 := eval₂_reverse_mul_pow (algebraMap (ZMod 2) (AdjoinRoot f)) (AdjoinRoot.root f)⁻¹ f
    rw [invOf_eq_inv, inv_inv] at h1
    have h3 : eval₂ (algebraMap (ZMod 2) (AdjoinRoot f)) (AdjoinRoot.root f)⁻¹ f = 0 := by
      rw [← aeval_def]; exact hfinv
    rw [h3] at h1
    rw [aeval_def]
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (inv_ne_zero hζ0))
  have hfdvd : f ∣ f.reverse := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]; exact hrev
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hX : (X : (ZMod 2)[X]) ∣ f := X_dvd_iff.mpr h0
    have hX2 := dvd_trans hX hdvd'
    rw [X_dvd_iff, coeff_sub, coeff_X_pow, coeff_one_zero] at hX2
    rw [if_neg (Ne.symm hp.ne_zero)] at hX2
    exact absurd hX2 (by decide)
  have hunit : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hmon : f.Monic := hunit _ (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hmonr : f.reverse.Monic := by
    unfold Monic
    rw [reverse_leadingCoeff]
    apply hunit
    rw [trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hf0)]
    exact hf0
  exact eq_of_monic_of_dvd_of_natDegree_le hmon hmonr hfdvd (reverse_natDegree_le f)

end AC7

open AutLimits AC7 in
/-- **Corollary 7** (even exponent of factors of prime-order automorphism logical actions;
arXiv:2609.19250v1, p. 78). Let `p ≥ 5` be a prime with `ord_p(2)` even and `Σ` an order-`p`
logical action induced by an automorphism gate on a stabilizer code encoding `k` logical qubits.
Then every irreducible factor of the cyclotomic polynomial `Φ_p` over `F₂` occurs in `χ_Σ` with even
exponent. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hord2 : Even (ord2 p)) (C : StabilizerCode Q k) (L : LogicalBasis C)
    (Sg : Sp (Fin k)) (hSg : Sg ∈ logicalActions L (autGates Q)) (hord : orderOf Sg = p) :
    ∀ f : (ZMod 2)[X], Irreducible f → f ∣ cyclotomic p (ZMod 2) →
      Even (nu f (toBMat Sg).charpoly) := by
  intro f hf hdvd
  have hdvd' : f ∣ X ^ p - 1 := dvd_trans hdvd (cyclotomic.dvd_X_pow_sub_one p (ZMod 2))
  exact (AutLimits.lemma_18 p hp hp5 C L Sg hSg hord f hf hdvd').2
    (self_recip p hp hp5 hord2 f hf hdvd)
