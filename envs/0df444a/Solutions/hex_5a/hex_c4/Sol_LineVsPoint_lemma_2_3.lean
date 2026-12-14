-- Prove2me | solution 1 for LineVsPoint.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:51:42.725154+00:00
-- url     : https://prove2.me/submissions/60e22b06-7b1f-4ac1-8fbc-a0101ed94918

import Definitions.hex_08.hex_2e.Def_LineVsPoint_dirDeriv

set_option autoImplicit false

universe u

open LineVsPoint

namespace P2M_5ac4fbf1

open MvPolynomial

variable {F : Type u} [Field F]

lemma dirDeriv_mul (lam : Fin 3 → F) (P Q : MvPolynomial (Fin 3) F) :
    dirDeriv lam (P * Q) = dirDeriv lam P * Q + P * dirDeriv lam Q := by
  simp only [dirDeriv, pderiv_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

lemma totalDegree_pderiv_le (i : Fin 3) (p : MvPolynomial (Fin 3) F) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le (fun m hm => ?_)
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : coeff (m + Finsupp.single i 1) p ≠ 0 := left_ne_zero_of_mul hm
  have h2 := le_totalDegree (mem_support_iff.mpr h1)
  have h3 : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  show (m.sum fun _ e => e) ≤ p.totalDegree - 1
  omega

lemma totalDegree_dirDeriv_le (lam : Fin 3 → F) (p : MvPolynomial (Fin 3) F) :
    (dirDeriv lam p).totalDegree ≤ p.totalDegree - 1 := by
  unfold dirDeriv
  refine totalDegree_finsetSum_le fun i _ => ?_
  exact (totalDegree_smul_le _ _).trans (totalDegree_pderiv_le i p)

lemma totalDegree_pos_of_irreducible {P : MvPolynomial (Fin 3) F} (hP : Irreducible P) :
    0 < P.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [totalDegree_eq_zero_iff_eq_C] at h
  apply hP.not_isUnit
  have hc : coeff 0 P ≠ 0 := by
    intro hc
    rw [hc, C_0] at h
    exact hP.ne_zero h
  rw [h]
  exact (Ne.isUnit hc).map C

lemma dirDeriv_eq_zero_of_dvd (lam : Fin 3 → F) (P : MvPolynomial (Fin 3) F)
    (hP : 0 < P.totalDegree) (h : P ∣ dirDeriv lam P) : dirDeriv lam P = 0 := by
  by_contra hne
  have h1 := totalDegree_le_of_dvd_of_isDomain h hne
  have h2 := totalDegree_dirDeriv_le lam P
  omega

lemma exists_pderiv_ne_zero [Fintype F] (P : MvPolynomial (Fin 3) F) (hP : Irreducible P) :
    ∃ j, pderiv j P ≠ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨p, hchar⟩ := CharP.exists F
  obtain ⟨n, hp, -⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar F p := ExpChar.prime hp
  have hdiv : ∀ m ∈ P.support, ∀ j, p ∣ m j := by
    intro m hm j
    by_cases hmj : m j = 0
    · simp [hmj]
    · have key := coeff_pderiv (i := j) P (m - Finsupp.single j 1)
      rw [h j, coeff_zero] at key
      have hle : Finsupp.single j 1 ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      rw [tsub_add_cancel_of_le hle] at key
      have e : (m - Finsupp.single j 1 : Fin 3 →₀ ℕ) j + 1 = m j := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hmj' : (((m - Finsupp.single j 1 : Fin 3 →₀ ℕ) j : ℕ) : F) + 1 = (m j : F) := by
        rw [← e]; simp
      rw [hmj'] at key
      have hc : coeff m P ≠ 0 := mem_support_iff.mp hm
      have : ((m j : ℕ) : F) = 0 := by
        rcases mul_eq_zero.mp key.symm with h' | h'
        · exact absurd h' hc
        · exact h'
      exact (CharP.cast_eq_zero_iff F p _).mp this
  set g : MvPolynomial (Fin 3) F := ∑ m ∈ P.support,
    monomial (Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m) (coeff m P) with hg_def
  have hg : expand p g = P := by
    rw [hg_def, map_sum]
    conv_rhs => rw [← support_sum_monomial_coeff P]
    apply Finset.sum_congr rfl
    intro m hm
    rw [expand_monomial]
    have hm' : p • Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m = m := by
      ext j
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hdiv m hm j)
    rw [hm']
  set f : MvPolynomial (Fin 3) F := map ((frobeniusEquiv F p).symm : F →+* F) g with hf_def
  have hf : f ^ p = P := by
    rw [← map_frobenius_expand p, hf_def, ← map_expand, map_map,
      frobenius_comp_frobeniusEquiv_symm, map_id, hg]
  rw [← hf] at hP
  exact not_irreducible_pow hp.one_lt.ne' hP

lemma card_bad_le [Fintype F] [DecidableEq F] (P : MvPolynomial (Fin 3) F) (j : Fin 3)
    (hj : pderiv j P ≠ 0) :
    (Finset.univ.filter (fun lam : Fin 3 → F => dirDeriv lam P = 0)).card ≤
      Fintype.card F ^ 2 := by
  have hcard : (Finset.univ : Finset (Fin 2 → F)).card = Fintype.card F ^ 2 := by
    simp [Finset.card_univ]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun lam => lam ∘ j.succAbove)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro lam hlam mu hmu heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hlam hmu
  have hoff : ∀ i, i ≠ j → lam i = mu i := by
    intro i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    exact congrFun heq k
  have hdiff : dirDeriv lam P - dirDeriv mu P = (lam j - mu j) • pderiv j P := by
    unfold dirDeriv
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · rw [sub_smul]
    · intro i _ hi
      rw [hoff i hi, sub_self]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlam, hmu, sub_zero] at hdiff
  have hj' : lam j = mu j := by
    rcases smul_eq_zero.mp hdiff.symm with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hj
  funext i
  by_cases hi : i = j
  · rw [hi]; exact hj'
  · exact hoff i hi

lemma card_le_totalDegree_prod (s : Multiset (MvPolynomial (Fin 3) F))
    (hs : ∀ x ∈ s, x ≠ 0 ∧ 0 < x.totalDegree) :
    Multiset.card s ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 ∧ 0 < x.totalDegree :=
      fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => (hs' 0 h).1 rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain ha.1 hprod]
    have := ih hs'
    omega

end P2M_5ac4fbf1

theorem solution :
    ∀ (F : Type u) [Field F] [Fintype F] (B : MvPolynomial (Fin 3) F), B ≠ 0 → Squarefree B →
      B.totalDegree < Fintype.card F →
      ∃ lam : Fin 3 → F, IsRelPrime B (dirDeriv lam B) := by
  intro F _ _ B hB0 hBsq hBdeg
  classical
  set q := Fintype.card F with hq
  let fs := (UniqueFactorizationMonoid.factors B).toFinset
  let bad : MvPolynomial (Fin 3) F → Finset (Fin 3 → F) :=
    fun P => Finset.univ.filter (fun lam => P ∣ dirDeriv lam B)
  have hbad : ∀ P ∈ fs, (bad P).card ≤ q ^ 2 := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor P hP
    have hprime := UniqueFactorizationMonoid.prime_of_factor P hP
    obtain ⟨Q, hQ⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hP
    have hPQ : ¬ P ∣ Q := by
      rintro ⟨R, rfl⟩
      exact hirr.not_isUnit (hBsq P ⟨R, by rw [hQ]; ring⟩)
    obtain ⟨j, hj⟩ := P2M_5ac4fbf1.exists_pderiv_ne_zero P hirr
    refine le_trans (Finset.card_le_card ?_) (P2M_5ac4fbf1.card_bad_le P j hj)
    intro lam hlam
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
    rw [hQ, P2M_5ac4fbf1.dirDeriv_mul] at hlam
    have h1 : P ∣ dirDeriv lam P * Q := (dvd_add_left (dvd_mul_right P _)).mp hlam
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact P2M_5ac4fbf1.dirDeriv_eq_zero_of_dvd lam P (P2M_5ac4fbf1.totalDegree_pos_of_irreducible hirr) h2
    · exact absurd h2 hPQ
  have hfs : fs.card ≤ B.totalDegree := by
    refine (Multiset.toFinset_card_le _).trans ?_
    refine (P2M_5ac4fbf1.card_le_totalDegree_prod _ ?_).trans ?_
    · intro x hx
      have hirr := UniqueFactorizationMonoid.irreducible_of_factor x hx
      exact ⟨hirr.ne_zero, P2M_5ac4fbf1.totalDegree_pos_of_irreducible hirr⟩
    · exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain
        (UniqueFactorizationMonoid.factors_prod hB0).dvd hB0
  have hunion : (fs.biUnion bad).card < (Finset.univ : Finset (Fin 3 → F)).card := by
    calc (fs.biUnion bad).card ≤ ∑ P ∈ fs, (bad P).card := Finset.card_biUnion_le
      _ ≤ ∑ P ∈ fs, q ^ 2 := Finset.sum_le_sum hbad
      _ = fs.card * q ^ 2 := by simp
      _ ≤ B.totalDegree * q ^ 2 := Nat.mul_le_mul_right _ hfs
      _ < q * q ^ 2 := by
          apply Nat.mul_lt_mul_of_pos_right hBdeg
          have : 0 < q := Fintype.card_pos
          positivity
      _ = (Finset.univ : Finset (Fin 3 → F)).card := by
          simp [Finset.card_univ, hq]; ring
  obtain ⟨lam, -, hlam⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨lam, ?_⟩
  intro d hdB hdD
  by_contra hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hB0 (zero_dvd_iff.mp hdB)
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  obtain ⟨P, hP, hpP⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hB0 hp (hpd.trans hdB)
  apply hlam
  rw [Finset.mem_biUnion]
  refine ⟨P, Multiset.mem_toFinset.mpr hP, ?_⟩
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hpP.symm.dvd.trans (hpd.trans hdD)
