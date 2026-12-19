-- Prove2me | solution 1 for UniformLayerSelectorExactMinimumDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T00:20:37.832832+00:00
-- url     : https://prove2.me/submissions/6097f151-0b4b-49b2-a93b-bd688de07190

import Definitions.hex_7c.hex_75.Def_UniformLayerSelector
import Mathlib.Tactic.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


private theorem choose_parity_step (n k : ℕ) :
    Nat.choose n k % 2 =
      (Nat.choose (n % 2) (k % 2) * Nat.choose (n / 2) (k / 2)) % 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
private theorem choose_add_pow_parity (k h s : ℕ)
    (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k) :
    Nat.choose (h + s) s % 2 = 1 := by
  induction k generalizing h s with
  | zero =>
      have : s = 0 := by simpa using hs
      subst s
      simp
  | succ k ih =>
      have hEven : h % 2 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        exact dvd_trans (by norm_num : 2 ∣ 2 ^ (k + 1)) hh
      have hhalf : 2 ^ k ∣ h / 2 := by
        apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_iff_mod_eq_zero.mpr hEven)).2
        simpa [pow_succ, Nat.mul_comm] using hh
      have shalf : s / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        rw [hpow] at hs
        omega
      have addhalf : (h + s) / 2 = h / 2 + s / 2 := by omega
      have hrec := choose_parity_step (h + s) s
      have sbit : s % 2 = 0 ∨ s % 2 = 1 := by omega
      cases sbit with
      | inl hs0 =>
          have sumBit : (h + s) % 2 = 0 := by omega
          rw [sumBit, hs0] at hrec
          simp only [Nat.choose_zero_right, one_mul] at hrec
          rw [addhalf, ih (h / 2) (s / 2) hhalf shalf] at hrec
          simpa using hrec
      | inr hs1 =>
          have sumBit : (h + s) % 2 = 1 := by omega
          rw [sumBit, hs1] at hrec
          simp only [Nat.choose_self, one_mul] at hrec
          rw [addhalf, ih (h / 2) (s / 2) hhalf shalf] at hrec
          simpa using hrec
private theorem choose_shifted_even (k h s j : ℕ)
    (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k)
    (hj : 1 ≤ j) (hjs : j ≤ s) :
    Nat.choose (h + (s - j)) s % 2 = 0 := by
  induction k generalizing h s j with
  | zero =>
      have hs0 : s = 0 := by simpa using hs
      omega
  | succ k ih =>
      have hEven : h % 2 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        exact dvd_trans (by norm_num : 2 ∣ 2 ^ (k + 1)) hh
      have hhalf : 2 ^ k ∣ h / 2 := by
        apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_iff_mod_eq_zero.mpr hEven)).2
        simpa [pow_succ, Nat.mul_comm] using hh
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
      have shalf : s / 2 < 2 ^ k := by rw [hpow] at hs; omega
      have sbit : s % 2 = 0 ∨ s % 2 = 1 := by omega
      have jbit : j % 2 = 0 ∨ j % 2 = 1 := by omega
      have hrec := choose_parity_step (h + (s - j)) s
      rcases sbit with hs0 | hs1 <;> rcases jbit with hj0 | hj1
      · -- even s and even j
        have nbit : (h + (s - j)) % 2 = 0 := by omega
        have jhalf : 1 ≤ j / 2 := by omega
        have jbound : j / 2 ≤ s / 2 := by omega
        have subhalf : (s - j) / 2 = s / 2 - j / 2 := by omega
        have nhalf : (h + (s - j)) / 2 = h / 2 + (s / 2 - j / 2) := by omega
        rw [nbit, hs0] at hrec
        simp only [Nat.choose_zero_right, one_mul] at hrec
        rw [nhalf, ih (h / 2) (s / 2) (j / 2) hhalf shalf jhalf jbound] at hrec
        simpa using hrec
      · -- even s and odd j
        have nbit : (h + (s - j)) % 2 = 1 := by omega
        have jhalf : 1 ≤ (j + 1) / 2 := by omega
        have jbound : (j + 1) / 2 ≤ s / 2 := by omega
        have subhalf : (s - j) / 2 = s / 2 - (j + 1) / 2 := by omega
        have nhalf : (h + (s - j)) / 2 = h / 2 + (s / 2 - (j + 1) / 2) := by omega
        rw [nbit, hs0] at hrec
        simp only [Nat.choose_zero_right, one_mul] at hrec
        rw [nhalf, ih (h / 2) (s / 2) ((j + 1) / 2) hhalf shalf jhalf jbound] at hrec
        simpa using hrec
      · -- odd s and even j
        have nbit : (h + (s - j)) % 2 = 1 := by omega
        have sHalf : (s - 1) / 2 < 2 ^ k := by omega
        have jhalf : 1 ≤ j / 2 := by omega
        have jbound : j / 2 ≤ (s - 1) / 2 := by omega
        have subhalf : (s - j) / 2 = (s - 1) / 2 - j / 2 := by omega
        have nhalf : (h + (s - j)) / 2 = h / 2 + ((s - 1) / 2 - j / 2) := by omega
        have sdiv : s / 2 = (s - 1) / 2 := by omega
        rw [nbit, hs1] at hrec
        simp only [Nat.choose_self, one_mul] at hrec
        rw [sdiv, nhalf, ih (h / 2) ((s - 1) / 2) (j / 2) hhalf sHalf jhalf jbound] at hrec
        simpa using hrec
      · -- odd s and odd j
        have nbit : (h + (s - j)) % 2 = 0 := by omega
        rw [nbit, hs1] at hrec
        simp [Nat.choose] at hrec
        exact hrec
private theorem eval_point_monomial {n : ℕ} (m : Fin n →₀ ℕ) (a : UniformLayerSelector.B)
    (S : Finset (Fin n)) :
    MvPolynomial.eval (UniformLayerSelector.point S) (MvPolynomial.monomial m a) =
      if m.support ⊆ S then a else 0 := by
  classical
  rw [MvPolynomial.eval_monomial]
  by_cases h : m.support ⊆ S
  · rw [if_pos h, Finsupp.prod_fintype]
    · have hall : ∀ i : Fin n, UniformLayerSelector.point S i ^ m i = 1 := by
        intro i
        by_cases his : i ∈ S
        · simp [UniformLayerSelector.point, his]
        · have hm : m i = 0 := by
            by_contra hm
            exact his (h (Finsupp.mem_support_iff.mpr hm))
          simp [UniformLayerSelector.point, his, hm]
      simp [hall]
    · intro i
      simp
  · rw [if_neg h]
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
    rw [Finsupp.prod_fintype m _ (by intro x; simp)]
    have hzero : UniformLayerSelector.point S i ^ m i = 0 := by
      change (if i ∈ S then (1 : UniformLayerSelector.B) else 0) ^ m i = 0
      simp [his, Finsupp.mem_support_iff.mp hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp
private theorem choose_shifted_count_even (k h s j : ℕ)
    (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k)
    (hj : 1 ≤ j) (hjs : j ≤ s) (hjs' : j ≤ h) :
    Nat.choose (h + s - j) (h - j) % 2 = 0 := by
  have htop : h + s - j = (h - j) + s := by omega
  rw [htop]
  have hsle : s ≤ (h - j) + s := by omega
  have hsymm := Nat.choose_symm (n := (h - j) + s) (k := s) hsle
  have hsub : (h - j + s) - s = h - j := by omega
  rw [hsub] at hsymm
  rw [hsymm]
  have htop' : h - j + s = h + (s - j) := by omega
  rw [htop']
  exact choose_shifted_even k h s j hh hs hj hjs
private noncomputable def layerSum {n : ℕ} (U : Finset (Fin n)) (h : ℕ)
    (p : UniformLayerSelector.Poly (Fin n)) : UniformLayerSelector.B :=
  ∑ S ∈ U.powersetCard h, MvPolynomial.eval (UniformLayerSelector.point S) p

private theorem layerSum_monomial {n : ℕ} (U : Finset (Fin n)) (h : ℕ)
    (m : Fin n →₀ ℕ) (a : UniformLayerSelector.B) :
    layerSum U h (MvPolynomial.monomial m a) =
      ((U.powersetCard h).filter (m.support ⊆ ·)).card • a := by
  classical
  unfold layerSum
  simp_rw [eval_point_monomial]
  rw [← Finset.sum_filter]
  simp
private theorem nat_even_smul_zero (a : UniformLayerSelector.B) {m : ℕ}
    (hm : m % 2 = 0) : m • a = 0 := by
  obtain ⟨q, rfl⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hm : 2 ∣ m)
  rw [show 2 * q = q * 2 by omega, mul_nsmul]
  have ht : (2 : UniformLayerSelector.B) = 0 := by decide
  simp [nsmul_eq_mul, ht]

private theorem layerSum_monomial_even {n : ℕ} (U : Finset (Fin n))
    (h s k j : ℕ) (m : Fin n →₀ ℕ) (a : UniformLayerSelector.B)
    (hU : U.card = h + s) (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k)
    (hmU : m.support ⊆ U) (hmcard : m.support.card = j)
    (hj : 1 ≤ j) (hjs : j ≤ s) (hjh : j ≤ h) :
    layerSum U h (MvPolynomial.monomial m a) = 0 := by
  rw [layerSum_monomial]
  rw [Finset.card_filter_powersetCard_subset m.support U h hmU (by omega)]
  rw [hmcard, hU]
  have hrewrite : h + s - j = h + (s - j) := by omega
  rw [hrewrite]
  apply nat_even_smul_zero
  rw [← hrewrite]
  exact choose_shifted_count_even k h s j hh hs hj hjs hjh
private theorem layerSum_term_zero {n : ℕ} (U : Finset (Fin n)) (h s k : ℕ)
    (p : UniformLayerSelector.Poly (Fin n)) (m : Fin n →₀ ℕ)
    (hU : U.card = h + s) (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k)
    (hpc : MvPolynomial.constantCoeff p = 0) (hdeg : p.totalDegree ≤ s)
    (hm : m ∈ p.support) :
    layerSum U h (MvPolynomial.monomial m (MvPolynomial.coeff m p)) = 0 := by
  classical
  by_cases hm0 : m = 0
  · subst m
    have hc : MvPolynomial.coeff 0 p = 0 := by
      rwa [← MvPolynomial.constantCoeff_eq]
    rw [layerSum_monomial, hc]
    simp
  · have hne : m.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr hm0
    have hjpos : 1 ≤ m.support.card := Finset.one_le_card.mpr hne
    have hsumle : m.support.card ≤ m.sum fun _ e => e := by
      calc
        m.support.card = ∑ i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr
            (Finsupp.mem_support_iff.mp hi)
        _ = m.sum fun _ e => e := rfl
    have hdegm : m.sum (fun _ e => e) ≤ p.totalDegree :=
      MvPolynomial.le_totalDegree hm
    have hjle : m.support.card ≤ s := le_trans (le_trans hsumle hdegm) hdeg
    by_cases hmU : m.support ⊆ U
    · by_cases hjh : m.support.card ≤ h
      · exact layerSum_monomial_even U h s k (m.support.card) m
          (MvPolynomial.coeff m p) hU hh hs hmU rfl hjpos hjle hjh
      · have hfilter : (U.powersetCard h).filter (m.support ⊆ ·) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro S hS hsub
          have hScard := (Finset.mem_powersetCard.mp hS).2
          have hJleS := Finset.card_le_card hsub
          omega
        rw [layerSum_monomial, hfilter]
        simp
    · have hfilter : (U.powersetCard h).filter (m.support ⊆ ·) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro S hS hsub
        exact hmU (hsub.trans (Finset.mem_powersetCard.mp hS).1)
      rw [layerSum_monomial, hfilter]
      simp
private theorem layerSum_eq_zero_of_degree {n : ℕ} (U : Finset (Fin n))
    (h s k : ℕ) (p : UniformLayerSelector.Poly (Fin n))
    (hU : U.card = h + s) (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k)
    (hpc : MvPolynomial.constantCoeff p = 0) (hdeg : p.totalDegree ≤ s) :
    layerSum U h p = 0 := by
  classical
  rw [MvPolynomial.as_sum p]
  unfold layerSum
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  simpa [layerSum] using
    layerSum_term_zero U h s k p m hU hh hs hpc hdeg hm
private theorem layerSum_eq_one_of_onLayer {n : ℕ} (U : Finset (Fin n)) (h : ℕ)
    (p : UniformLayerSelector.Poly (Fin n))
    (hon : UniformLayerSelector.OnLayer h p) :
    layerSum U h p = (Nat.choose U.card h : UniformLayerSelector.B) := by
  classical
  unfold layerSum
  calc
    (∑ S ∈ U.powersetCard h, MvPolynomial.eval (UniformLayerSelector.point S) p) =
        ∑ S ∈ U.powersetCard h, (1 : UniformLayerSelector.B) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact hon S (Finset.mem_powersetCard.mp hS).2
    _ = (Nat.choose U.card h : UniformLayerSelector.B) := by
      simp [Finset.card_powersetCard]

private theorem choose_layer_odd (k h s : ℕ)
    (hh : 2 ^ k ∣ h) (hs : s < 2 ^ k) :
    (Nat.choose (h + s) h : UniformLayerSelector.B) = 1 := by
  have hsle : h ≤ h + s := by omega
  have hsymm := Nat.choose_symm (n := h + s) (k := h) hsle
  have hsub : h + s - h = s := by omega
  rw [hsub] at hsymm
  have hpar : Nat.choose (h + s) h % 2 = 1 := by
    rw [← hsymm]
    exact choose_add_pow_parity k h s hh hs
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).2
  change Nat.choose (h + s) h % 2 = 1 % 2
  simpa using hpar
private theorem lower_bound (n h : ℕ) (hpos : 1 ≤ h) (hle : h ≤ n)
    (q : UniformLayerSelector.Poly (Fin n))
    (hq : UniformLayerSelector.IsLayerSelector h q) :
    min (2 ^ Nat.factorization h 2) (n - h + 1) ≤ q.totalDegree := by
  let k := Nat.factorization h 2
  let t := 2 ^ k
  let s := min (t - 1) (n - h)
  have hneq : h ≠ 0 := by omega
  have hdiv : 2 ^ k ∣ h := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hneq).2 (le_rfl)
  have hslt : s < 2 ^ k := by
    dsimp [s, t]
    have htpos : 1 ≤ 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    omega
  have hsumle : h + s ≤ n := by
    dsimp [s]
    omega
  have htarget : min (2 ^ k) (n - h + 1) = s + 1 := by
    dsimp [s, t]
    by_cases hcase : 2 ^ k - 1 ≤ n - h
    · simp [min_eq_left (by omega : 2 ^ k ≤ n - h + 1)]
      omega
    · simp [min_eq_right (by omega : n - h + 1 ≤ 2 ^ k)]
      omega
  by_contra hdegree
  have hdeg : q.totalDegree ≤ s := by
    rw [htarget] at hdegree
    omega
  obtain ⟨U, hUsub, hUcard⟩ :=
    Finset.exists_subset_card_eq (α := Fin n) (s := Finset.univ) (n := h + s)
      (by simpa using hsumle)
  have hU : U.card = h + s := hUcard
  have hsumzero :=
    layerSum_eq_zero_of_degree U h s k q hU hdiv hslt hq.1 hdeg
  have hsumone := layerSum_eq_one_of_onLayer U h q hq.2
  rw [hUcard, choose_layer_odd k h s hdiv hslt] at hsumone
  rw [hsumzero] at hsumone
  norm_num at hsumone
private theorem choose_pow_two_odd (k h : ℕ)
    (hdiv : 2 ^ k ∣ h) (hnot : ¬ 2 ^ (k + 1) ∣ h) :
    Nat.choose h (2 ^ k) % 2 = 1 := by
  induction k generalizing h with
  | zero =>
      have hbit : h % 2 = 1 := by
        have hlt : h % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : h % 2 ≠ 0 := by
          intro hz
          exact hnot (Nat.dvd_iff_mod_eq_zero.mpr hz)
        omega
      have hrec := choose_parity_step h 1
      rw [hbit] at hrec
      simpa using hrec
  | succ k ih =>
      have hEven : h % 2 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        exact dvd_trans (by norm_num : 2 ∣ 2 ^ (k + 1)) hdiv
      have hhalf : 2 ^ k ∣ h / 2 := by
        apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_iff_mod_eq_zero.mpr hEven)).2
        simpa [pow_succ, Nat.mul_comm] using hdiv
      have hnotHalf : ¬ 2 ^ (k + 1) ∣ h / 2 := by
        intro hd
        have hmul : 2 * 2 ^ (k + 1) ∣ h :=
          (Nat.dvd_div_iff_mul_dvd (Nat.dvd_iff_mod_eq_zero.mpr hEven)).1 hd
        apply hnot
        convert hmul using 1 <;> simp [pow_succ, Nat.mul_comm]
      have hrec := choose_parity_step h (2 ^ (k + 1))
      have hpowbit : 2 ^ (k + 1) % 2 = 0 := by
        simp [pow_succ]
      have hpowdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [pow_succ]
        omega
      have hrec' : Nat.choose h (2 ^ (k + 1)) % 2 =
          Nat.choose (h / 2) (2 ^ k) % 2 := by
        simpa [hEven, hpowbit, hpowdiv, Nat.choose_zero_right] using hrec
      rw [ih (h / 2) hhalf hnotHalf] at hrec'
      exact hrec'

private theorem choose_power_factorization_odd (h : ℕ) (hh : 1 ≤ h) :
    Nat.choose h (2 ^ Nat.factorization h 2) % 2 = 1 := by
  let k := Nat.factorization h 2
  have hneq : h ≠ 0 := by omega
  have hdiv : 2 ^ k ∣ h := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hneq).2 (le_rfl)
  have hnot : ¬ 2 ^ (k + 1) ∣ h := by
    intro hd
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hneq).1 hd
    omega
  simpa [k] using choose_pow_two_odd k h hdiv hnot

private theorem eval_var_prod_point {n : ℕ} (A S : Finset (Fin n)) :
    MvPolynomial.eval (UniformLayerSelector.point S)
      (∏ i ∈ A, (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))) =
        if A ⊆ S then 1 else 0 := by
  classical
  rw [map_prod]
  by_cases h : A ⊆ S
  · rw [if_pos h, Finset.prod_eq_one]
    intro i hi
    simp [UniformLayerSelector.point, h hi]
  · rw [if_neg h]
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
    have hz : UniformLayerSelector.point S i = 0 := by
      simp [UniformLayerSelector.point, his]
    rw [Finset.prod_eq_zero hi]
    simp [hz]

private noncomputable def elementaryPoly {n : ℕ} (t : ℕ) :
    UniformLayerSelector.Poly (Fin n) :=
  ∑ A ∈ Finset.univ.powersetCard t,
    ∏ i ∈ A, (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))

private theorem elementaryPoly_eval {n : ℕ} (t : ℕ) (S : Finset (Fin n)) :
    MvPolynomial.eval (UniformLayerSelector.point S) (elementaryPoly t) =
      (Nat.choose S.card t : UniformLayerSelector.B) := by
  classical
  unfold elementaryPoly
  simp only [map_sum, eval_var_prod_point]
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.powersetCard t).filter (· ⊆ S) = S.powersetCard t := by
    ext A
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilter]
  simp [Finset.card_powersetCard]

private theorem elementaryPoly_zeroConstant {n : ℕ} {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.constantCoeff (elementaryPoly (n := n) t) = 0 := by
  classical
  unfold elementaryPoly
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro A hA
  have hcard := (Finset.mem_powersetCard.mp hA).2
  have hne : A.Nonempty := by
    by_contra h
    have : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    omega
  obtain ⟨i, hi⟩ := hne
  rw [map_prod]
  rw [Finset.prod_eq_zero hi]
  · simp [MvPolynomial.constantCoeff_X]

private theorem elementaryPoly_onLayer (n h : ℕ) (hh : 1 ≤ h) :
    UniformLayerSelector.OnLayer h
      (elementaryPoly (n := n) (2 ^ Nat.factorization h 2)) := by
  intro S hS
  rw [elementaryPoly_eval, hS]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).2
  change Nat.choose h (2 ^ Nat.factorization h 2) % 2 = 1 % 2
  simpa using choose_power_factorization_odd h hh

private theorem elementaryPoly_selector (n h : ℕ) (hh : 1 ≤ h) :
    UniformLayerSelector.IsLayerSelector h
      (elementaryPoly (n := n) (2 ^ Nat.factorization h 2)) := by
  constructor
  · apply elementaryPoly_zeroConstant
    exact Nat.one_le_pow _ _ (by norm_num)
  · exact elementaryPoly_onLayer n h hh
private theorem elementaryPoly_degree {n : ℕ} (t : ℕ) :
    (elementaryPoly (n := n) t).totalDegree ≤ t := by
  classical
  unfold elementaryPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro A hA
  have hcard := (Finset.mem_powersetCard.mp hA).2
  calc
    (∏ i ∈ A, (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))).totalDegree
        ≤ ∑ i ∈ A, (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
    _ = A.card := by simp
    _ = t := hcard
private noncomputable def orPoly {n : ℕ} (T : Finset (Fin n)) :
    UniformLayerSelector.Poly (Fin n) :=
  1 + ∏ i ∈ T, (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n)))

private theorem orPoly_selector (n h : ℕ) (T : Finset (Fin n))
    (hT : T.card = n - h + 1) :
    UniformLayerSelector.IsLayerSelector h (orPoly T) := by
  classical
  constructor
  · change MvPolynomial.constantCoeff (orPoly T) = 0
    unfold orPoly
    rw [map_add, map_one, map_prod]
    have hc : ∀ i ∈ T,
        MvPolynomial.constantCoeff
          (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))) = 1 := by
      intro i hi
      simp
    rw [Finset.prod_eq_one hc]
    decide
  · intro S hS
    have hint : (S ∩ T).Nonempty := by
      by_contra hnone
      have hdis : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro i hiS hiT
        exact hnone ⟨i, Finset.mem_inter.mpr ⟨hiS, hiT⟩⟩
      have hcard := Finset.card_union_of_disjoint hdis
      have hle : (S ∪ T).card ≤ n := by
        simpa using (Finset.card_le_univ (S ∪ T))
      rw [hS, hT] at hcard
      omega
    obtain ⟨i, hi⟩ := hint
    have hiS := (Finset.mem_inter.mp hi).1
    have hiT := (Finset.mem_inter.mp hi).2
    unfold orPoly
    rw [map_add, map_one, map_prod]
    have hzero : MvPolynomial.eval (UniformLayerSelector.point S)
        (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))) = 0 := by
      simp [UniformLayerSelector.point, hiS]
      decide
    rw [Finset.prod_eq_zero hiT hzero]
    simp

private theorem orPoly_degree {n : ℕ} (T : Finset (Fin n)) :
    (orPoly T).totalDegree ≤ T.card := by
  classical
  unfold orPoly
  have hfactor : ∀ i ∈ T,
      (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))).totalDegree ≤ 1 := by
    intro i hi
    calc
      (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))).totalDegree
          ≤ max (MvPolynomial.totalDegree (1 : UniformLayerSelector.Poly (Fin n)))
              (MvPolynomial.totalDegree (MvPolynomial.X i)) :=
            MvPolynomial.totalDegree_add _ _
      _ = 1 := by simp
  have hprod : (∏ i ∈ T,
      (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n)))).totalDegree ≤ T.card := by
    calc
      _ ≤ ∑ i ∈ T,
          (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i hi => hfactor i hi
      _ = T.card := by simp
  calc
    (1 + ∏ i ∈ T,
        (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n)))).totalDegree
        ≤ max (MvPolynomial.totalDegree (1 : UniformLayerSelector.Poly (Fin n)))
            (MvPolynomial.totalDegree
              (∏ i ∈ T, (1 + (MvPolynomial.X i : UniformLayerSelector.Poly (Fin n))))) :=
          MvPolynomial.totalDegree_add _ _
    _ ≤ T.card := max_le (by simp) hprod
private theorem exists_attaining (n h : ℕ) (hpos : 1 ≤ h) (hle : h ≤ n) :
    ∃ p : UniformLayerSelector.Poly (Fin n),
      UniformLayerSelector.IsLayerSelector h p ∧
      p.totalDegree = min (2 ^ Nat.factorization h 2) (n - h + 1) := by
  let t := 2 ^ Nat.factorization h 2
  let klen := n - h + 1
  by_cases hsmall : t ≤ klen
  · let p := elementaryPoly (n := n) t
    have hp : UniformLayerSelector.IsLayerSelector h p := by
      dsimp [p, t]
      exact elementaryPoly_selector n h hpos
    have hdeg : p.totalDegree ≤ t := by
      dsimp [p]
      exact elementaryPoly_degree t
    have hlow := lower_bound n h hpos hle p hp
    have hmin : min (2 ^ Nat.factorization h 2) (n - h + 1) = t := by
      dsimp [t, klen] at hsmall ⊢
      exact min_eq_left hsmall
    refine ⟨p, hp, ?_⟩
    rw [hmin]
    exact le_antisymm hdeg (by simpa [hmin] using hlow)
  · have hlarge : klen ≤ t := by
      dsimp [klen, t]
      omega
    have hklen : klen ≤ n := by
      dsimp [klen]
      omega
    obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.exists_subset_card_eq (α := Fin n) (s := Finset.univ) (n := klen)
        (by simpa using hklen)
    let p := orPoly T
    have hp : UniformLayerSelector.IsLayerSelector h p := by
      dsimp [p]
      exact orPoly_selector n h T (by simpa [klen] using hTcard)
    have hdeg : p.totalDegree ≤ klen := by
      dsimp [p]
      simpa [hTcard] using orPoly_degree T
    have hlow := lower_bound n h hpos hle p hp
    have hmin : min (2 ^ Nat.factorization h 2) (n - h + 1) = klen := by
      dsimp [klen, t] at hlarge ⊢
      exact min_eq_right hlarge
    refine ⟨p, hp, ?_⟩
    rw [hmin]
    exact le_antisymm hdeg (by simpa [hmin] using hlow)

/-- Exact minimum ordinary total degree for zero-constant selectors of a full Hamming layer. -/
theorem solution : UniformLayerSelector.Statement := by
  intro n h hpos hle
  refine ⟨hpos, hle, ?_⟩
  obtain ⟨p, hp, hdegree⟩ := exists_attaining n h hpos hle
  refine ⟨p, hp, hdegree, ?_⟩
  intro q hq
  exact lower_bound n h hpos hle q hq
#print axioms solution
