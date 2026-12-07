-- Prove2me | solution 1 for SmallBiasPRF.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:39:31.265229+00:00
-- url     : https://prove2.me/submissions/3122500f-1fe2-492a-b019-8b86befc76b3

import Mathlib
import Definitions.hex_2f.hex_1b.Def_SmallBiasPRF_Lambda
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly

open Module SmallBiasPRF

/-- **Lemma 18**: the degree of the point-function polynomial detects contraction. -/
theorem solution (n : ℕ) [NeZero n] (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (S : (Fin n → ZMod 2) → ZMod 3) :
    ((statePoly X ω S).deg < Module.finrank (ZMod 2) (VB B) ↔ 1 ≤ gap X ω S) ∧
      (1 ≤ gap X ω S ↔ IsNoncontracting B S) := by
  classical
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  -- basic facts about ω
  have hω_ne : ω ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  have hω_ne1 : ω ≠ 1 := by
    intro h; rw [h] at hω
    have : (1 : K) = 0 := by linear_combination hω - h2K
    exact one_ne_zero this
  have hω2 : ω ^ 2 = ω + 1 := by linear_combination hω - (ω + 1) * h2K
  -- casting an odd natural into K gives 1
  have castodd : ∀ m : ℕ, m % 2 = 1 → (m : K) = 1 := by
    intro m hm
    obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
    subst hj
    push_cast
    rw [h2K]; ring
  -- the 𝔽₄ linear independence argument
  have key : ∀ p q : ℕ, (p : K) + (q : K) * ω = 0 ↔ (2 ∣ p ∧ 2 ∣ q) := by
    intro p q
    constructor
    · intro h
      by_cases hdp : 2 ∣ p <;> by_cases hdq : 2 ∣ q
      · exact ⟨hdp, hdq⟩
      · exfalso
        have hpc : (p : K) = 0 := (CharP.cast_eq_zero_iff K 2 p).mpr hdp
        have hqc : (q : K) = 1 := castodd q (by omega)
        rw [hpc, hqc, one_mul, zero_add] at h
        exact hω_ne h
      · exfalso
        have hpc : (p : K) = 1 := castodd p (by omega)
        have hqc : (q : K) = 0 := (CharP.cast_eq_zero_iff K 2 q).mpr hdq
        rw [hpc, hqc, zero_mul, add_zero] at h
        exact one_ne_zero h
      · exfalso
        have hpc : (p : K) = 1 := castodd p (by omega)
        have hqc : (q : K) = 1 := castodd q (by omega)
        rw [hpc, hqc, one_mul] at h
        apply hω_ne1
        linear_combination h - h2K
    · rintro ⟨hdp, hdq⟩
      rw [(CharP.cast_eq_zero_iff K 2 p).mpr hdp, (CharP.cast_eq_zero_iff K 2 q).mpr hdq,
        zero_mul, add_zero]
  -- the top coefficient of the state polynomial
  have hcoeff : (statePoly X ω S) (Finset.univ : Finset ι) = ∑ a ∈ B, ω ^ (S a).val := by
    rw [statePoly, Finset.sum_apply]
    simp only [Pi.smul_apply, delta, Finset.subset_univ, if_true, smul_eq_mul, mul_one]
    rw [Finset.sum_attach B (fun a => ω ^ (S a).val)]
  -- regroup the top coefficient by the value of S
  have hsum3 : (∑ a ∈ B, ω ^ (S a).val)
      = (countVal B S 0 : K) * ω ^ (0 : ℕ) + (countVal B S 1 : K) * ω ^ (1 : ℕ)
        + (countVal B S 2 : K) * ω ^ (2 : ℕ) := by
    have step1 : (∑ a ∈ B, ω ^ (S a).val)
        = ∑ r : ZMod 3, (countVal B S r : K) * ω ^ (r.val) := by
      rw [← Finset.sum_fiberwise B S (fun a => ω ^ (S a).val)]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hcongr : ∀ a ∈ B.filter (fun a => S a = r), ω ^ (S a).val = ω ^ (r.val) := by
        intro a ha; rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, countVal, nsmul_eq_mul]
    rw [step1]
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have v0 : (0 : ZMod 3).val = 0 := by decide
    have v1 : (1 : ZMod 3).val = 1 := by decide
    have v2 : (2 : ZMod 3).val = 2 := by decide
    rw [v0, v1, v2]; ring
  -- parity characterisation
  have hpar : (∑ a ∈ B, ω ^ (S a).val) = 0 ↔ IsNoncontracting B S := by
    rw [hsum3, pow_zero, pow_one, hω2]
    rw [show (countVal B S 0 : K) * 1 + (countVal B S 1 : K) * ω + (countVal B S 2 : K) * (ω + 1)
        = ((countVal B S 0 : K) + (countVal B S 2 : K))
          + ((countVal B S 1 : K) + (countVal B S 2 : K)) * ω from by ring]
    rw [← Nat.cast_add, ← Nat.cast_add, key]
    unfold IsNoncontracting
    omega
  -- degree ≤ D_B
  set D := Module.finrank (ZMod 2) (VB B) with hD
  have hcard : Fintype.card ι = D := by
    rw [hD, ← Module.finrank_eq_card_basis X, Subspace.dual_finrank_eq]
  have hdeg_le : (statePoly X ω S).deg ≤ D := by
    simp only [MLPoly.deg]
    apply Finset.sup_le
    intro I _
    calc I.card ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.subset_univ I)
      _ = D := by rw [Finset.card_univ, hcard]
  -- deg < D ↔ top coefficient vanishes
  have hdeg_lt : (statePoly X ω S).deg < D ↔ (statePoly X ω S) (Finset.univ : Finset ι) = 0 := by
    constructor
    · intro hlt
      by_contra hne
      have hmem : (Finset.univ : Finset ι)
          ∈ Finset.univ.filter (fun I => (statePoly X ω S) I ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
      have hge : D ≤ (statePoly X ω S).deg := by
        simp only [MLPoly.deg]
        calc D = (Finset.univ : Finset ι).card := by rw [Finset.card_univ, hcard]
          _ ≤ _ := Finset.le_sup hmem
      omega
    · intro h0
      have hDpos : 1 ≤ D := by
        rcases Nat.eq_zero_or_pos D with hD0 | hpos
        · exfalso
          have hbot : VB B = ⊥ := Submodule.finrank_eq_zero.mp hD0
          have hall : ∀ b ∈ B, b = 0 := by
            intro b hb
            have hbv : b ∈ VB B := Submodule.subset_span hb
            rw [hbot, Submodule.mem_bot] at hbv; exact hbv
          obtain ⟨b0, hb0⟩ := hB
          have hBeq : B = {0} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            exact ⟨by rw [← hall b0 hb0]; exact hb0, fun x hx => hall x hx⟩
          have hne : (statePoly X ω S) (Finset.univ : Finset ι) ≠ 0 := by
            rw [hcoeff, hBeq, Finset.sum_singleton]
            exact pow_ne_zero _ hω_ne
          exact hne h0
        · exact hpos
      simp only [MLPoly.deg]
      rw [Finset.sup_lt_iff (by exact hDpos)]
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      have hIne : I ≠ Finset.univ := by rintro rfl; exact hI h0
      have hss : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hIne
      calc I.card < (Finset.univ : Finset ι).card := Finset.card_lt_card hss
        _ = D := by rw [Finset.card_univ, hcard]
  -- 1 ≤ gap ↔ deg < D
  have hg : 1 ≤ gap X ω S ↔ (statePoly X ω S).deg < D := by
    simp only [gap, hD]; omega
  refine ⟨?_, ?_⟩
  · rw [hg]
  · rw [hg, hdeg_lt, hcoeff]; exact hpar
