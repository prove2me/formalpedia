-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:01:58.190008+00:00
-- url     : https://prove2.me/submissions/472e9aaa-c118-43bc-b06e-501002aeccdb

import Definitions.hex_c6.hex_89.Def_HodgeComputerFPT_NormContactMap_Dominant1
import Theorems.hex_1f.hex_c8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_alg_toolkit

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

private theorem mvPolynomial_aeval_injective_of_jac_det_ne_zero {F : Type} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := F) g) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit.mvPolynomial_aeval_injective_of_jac_det_ne_zero g piv x₀ hdet

private def IsEvenDeg {R : Type*} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin 4) R) : Prop :=
  ∀ e ∈ p.support, e 0 + e 1 + e 2 + e 3 = d ∧ Even (e 2 + e 3)

private def IsOddDeg {R : Type*} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin 4) R) : Prop :=
  ∀ e ∈ p.support, e 0 + e 1 + e 2 + e 3 = d ∧ Odd (e 2 + e 3)

private theorem isEvenDeg_monomial {R : Type*} [CommRing R] {t : Tuple} {c : R} {d : ℕ}
    (hd : totalDeg t = d) (he : yParity t = 0) :
    IsEvenDeg d (MvPolynomial.monomial (toExp t) c) := by
  intro e hmem
  have heq : e = toExp t := by
    have hne := MvPolynomial.mem_support_iff.mp hmem
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h; exact hne (by simp [Ne.symm h])
  subst heq
  refine ⟨hd, ?_⟩
  have hm : (t 2 + t 3) % 2 = 0 := he
  exact Nat.even_iff.mpr hm

private theorem isOddDeg_monomial {R : Type*} [CommRing R] {t : Tuple} {c : R} {d : ℕ}
    (hd : totalDeg t = d) (ho : yParity t = 1) :
    IsOddDeg d (MvPolynomial.monomial (toExp t) c) := by
  intro e hmem
  have heq : e = toExp t := by
    have hne := MvPolynomial.mem_support_iff.mp hmem
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h; exact hne (by simp [Ne.symm h])
  subst heq
  refine ⟨hd, ?_⟩
  have hm : (t 2 + t 3) % 2 = 1 := ho
  exact Nat.odd_iff.mpr hm

private theorem isEvenDeg_add {R : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial (Fin 4) R}
    (hp : IsEvenDeg d p) (hq : IsEvenDeg d q) : IsEvenDeg d (p + q) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hp e h
  · exact hq e h

private theorem isEvenDeg_sub {R : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial (Fin 4) R}
    (hp : IsEvenDeg d p) (hq : IsEvenDeg d q) : IsEvenDeg d (p - q) := by
  intro e he
  rw [sub_eq_add_neg] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hp e h
  · exact hq e (by simpa [MvPolynomial.support_neg] using h)

private theorem isEvenDeg_sum {R ι : Type*} [CommRing R] {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) (hf : ∀ i ∈ s, IsEvenDeg d (f i)) :
    IsEvenDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isEvenDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isOddDeg_sum {R ι : Type*} [CommRing R] {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) (hf : ∀ i ∈ s, IsOddDeg d (f i)) :
    IsOddDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hf a (Finset.mem_insert_self a s) e h
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) e h

private theorem isEvenDeg_mul_even {R : Type*} [CommRing R] {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin 4) R} (hp : IsEvenDeg d1 p) (hq : IsEvenDeg d2 q) :
    IsEvenDeg (d1 + d2) (p * q) := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  obtain ⟨h1, he1⟩ := hp a ha
  obtain ⟨h2, he2⟩ := hq b hb
  refine ⟨by simp [Finsupp.add_apply]; omega, ?_⟩
  simp only [Finsupp.add_apply]
  have : a 2 + b 2 + (a 3 + b 3) = (a 2 + a 3) + (b 2 + b 3) := by omega
  rw [this]; exact he1.add he2

private theorem isEvenDeg_mul_odd {R : Type*} [CommRing R] {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin 4) R} (hp : IsOddDeg d1 p) (hq : IsOddDeg d2 q) :
    IsEvenDeg (d1 + d2) (p * q) := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  obtain ⟨h1, ho1⟩ := hp a ha
  obtain ⟨h2, ho2⟩ := hq b hb
  refine ⟨by simp [Finsupp.add_apply]; omega, ?_⟩
  simp only [Finsupp.add_apply]
  have : a 2 + b 2 + (a 3 + b 3) = (a 2 + a 3) + (b 2 + b 3) := by omega
  rw [this]; exact ho1.add_odd ho2

private def e44Idx (a0 a1 a2 : ℕ) : Fin 44 :=
  let base : ℕ :=
    match a0, a1 with
    | 0, 0 => 0  | 0, 2 => 7  | 0, 4 => 12 | 0, 6 => 15
    | 1, 1 => 16 | 1, 3 => 21 | 1, 5 => 24
    | 2, 0 => 25 | 2, 2 => 30 | 2, 4 => 33
    | 3, 1 => 34 | 3, 3 => 37
    | 4, 0 => 38 | 4, 2 => 41
    | 5, 1 => 42 | 6, 0 => 43
    | _, _ => 0
  if h : base + a2 < 44 then ⟨base + a2, h⟩ else ⟨0, by omega⟩

private theorem e44Idx_spec :
    ∀ a0 : Fin 7, ∀ a1 : Fin 7, ∀ a2 : Fin 7,
      a0.val + a1.val + a2.val ≤ 6 → (a0.val + a1.val) % 2 = 0 →
      E44 (e44Idx a0.val a1.val a2.val) 0 = a0.val ∧
      E44 (e44Idx a0.val a1.val a2.val) 1 = a1.val ∧
      E44 (e44Idx a0.val a1.val a2.val) 2 = a2.val := by decide

private theorem E44_surj_even6 (a0 a1 a2 a3 : ℕ)
    (hdeg : a0 + a1 + a2 + a3 = 6) (hev : (a2 + a3) % 2 = 0) :
    ∃ e : Fin 44, E44 e = ![a0, a1, a2, a3] := by
  have ha0 : a0 < 7 := by omega
  have ha1 : a1 < 7 := by omega
  have ha2 : a2 < 7 := by omega
  have hsum : a0 + a1 + a2 ≤ 6 := by omega
  have h01 : (a0 + a1) % 2 = 0 := by omega
  obtain ⟨h0, h1, h2⟩ := e44Idx_spec ⟨a0, ha0⟩ ⟨a1, ha1⟩ ⟨a2, ha2⟩ hsum h01
  dsimp only at h0 h1 h2
  refine ⟨e44Idx a0 a1 a2, ?_⟩
  have hdk : E44 (e44Idx a0 a1 a2) 0 + E44 (e44Idx a0 a1 a2) 1 +
      E44 (e44Idx a0 a1 a2) 2 + E44 (e44Idx a0 a1 a2) 3 = 6 := E44_deg (e44Idx a0 a1 a2)
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change E44 (e44Idx a0 a1 a2) 3 = a3; omega

/-- Every polynomial `psiPoly z` lies in the 44-dimensional `σ`-even sextic span `E44`. -/
theorem psiPoly_eq_sum_E44 {R : Type*} [CommRing R] (z : Fin 45 → R) :
    psiPoly z = ∑ e : Fin 44, MvPolynomial.monomial (toExp (E44 e)) (psiCoord e z) := by
  have hQ1 : IsEvenDeg 2 (polyQ1 z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (Q1Mons_deg i) (Q1Mons_even i)
  have hQ2 : IsEvenDeg 2 (polyQ2 z) :=
    isEvenDeg_add (isEvenDeg_monomial (by decide) (by decide))
      (isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (Q2Mons_deg i) (Q2Mons_even i))
  have hg2 : IsEvenDeg 4 (polyG2 z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (g2Mons_deg i) (g2Mons_even i)
  have hA : IsEvenDeg 3 (polyA z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (AMons_deg i) (AMons_even i)
  have hB : IsOddDeg 3 (polyB z) :=
    isOddDeg_sum _ _ fun i _ => isOddDeg_monomial (BMons_deg i) (BMons_odd i)
  have hpsi : IsEvenDeg 6 (psiPoly z) := by
    unfold psiPoly
    have h1 : IsEvenDeg 6 ((polyQ1 z) ^ 3) := by
      rw [pow_succ, pow_two]
      exact isEvenDeg_mul_even (isEvenDeg_mul_even hQ1 hQ1) hQ1
    have h2 : IsEvenDeg 6 (polyQ2 z * polyG2 z) := isEvenDeg_mul_even hQ2 hg2
    have h3 : IsEvenDeg 6 ((polyA z) ^ 2) := by rw [pow_two]; exact isEvenDeg_mul_even hA hA
    have h4 : IsEvenDeg 6 ((polyB z) ^ 2) := by rw [pow_two]; exact isEvenDeg_mul_odd hB hB
    exact isEvenDeg_sub (isEvenDeg_add (isEvenDeg_add h1 h2) h3) h4
  ext m
  rw [coeff_finset_sum]
  simp only [MvPolynomial.coeff_monomial, psiCoord]
  by_cases hm : m ∈ (psiPoly z).support
  · obtain ⟨hdeg, hev⟩ := hpsi m hm
    obtain ⟨e, he⟩ := E44_surj_even6 (m 0) (m 1) (m 2) (m 3) hdeg (Nat.even_iff.mp hev)
    have hmeq : toExp (E44 e) = m := by
      rw [he]; ext i; fin_cases i <;> rfl
    rw [Finset.sum_eq_single e]
    · simp [hmeq]
    · intro b _ hbe
      have hne : toExp (E44 b) ≠ m := fun h =>
        hbe (FptMonomials.E44_injective (toExp_injective (h.trans hmeq.symm)))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with heq
    · subst heq; exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

/-- Pulling `universalH ℂ` back along `psiPullback ℂ : ℂ[t] →ₐ[ℂ] ℂ[z]` yields `psiPoly zVars`. -/
theorem map_universalH_psiPullback :
    MvPolynomial.map (psiPullback ℂ).toRingHom (FptMonomials.universalH ℂ) = psiPoly zVars := by
  rw [psiPoly_eq_sum_E44 zVars]
  simp only [FptMonomials.universalH, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, psiPullback, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  rfl

/-- Exact Jacobian identity `∂_j (psiCoordPoly ℂ e) = psiJac zVars e j`. -/
theorem pderiv_psiCoordPoly_eq_psiJac (e : Fin 44) (j : Fin 45) :
    MvPolynomial.pderiv j (psiCoordPoly ℂ e) = psiJac zVars e j := by
  let D : Derivation ℤ ZPoly ZPoly := @FptSymbols.pderivInt ℂ (Fin 45) _ _ (Ring.toIntAlgebra _) j
  let CD := @FptSymbols.coefficientDerivation ZPoly (Fin 4) _ _ (Ring.toIntAlgebra _) D
  have hCDm : ∀ (m : Exp) (a : ZPoly), CD (MvPolynomial.monomial m a) = MvPolynomial.monomial m (D a) :=
    fun m a => @FptSymbols.coefficientDerivation_monomial ZPoly (Fin 4) _ _ (Ring.toIntAlgebra _) D m a
  have hDz : ∀ k : Fin 45, D (zVars k) = if k = j then 1 else 0 := by
    intro k
    change MvPolynomial.pderiv j (MvPolynomial.X k : ZPoly) = _
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  have hQ1 : CD (polyQ1 zVars) =
      if h0 : j.val < 5 then MvPolynomial.monomial (toExp (Q1Mons ⟨j.val, h0⟩)) 1 else 0 := by
    unfold polyQ1
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h0 : j.val < 5
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val, h0⟩]
      · have heq : (⟨j.val, by omega⟩ : Fin 45) = j := Fin.ext rfl
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext hv)
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h0, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : i.val = j.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte, map_zero]
  have hQ2 : CD (polyQ2 zVars) =
      if h1 : 5 ≤ j.val ∧ j.val < 10 then MvPolynomial.monomial (toExp (Q2Mons ⟨j.val - 5, by omega⟩)) 1 else 0 := by
    unfold polyQ2
    rw [map_add, map_sum, hCDm, Derivation.map_one_eq_zero, map_zero, zero_add]
    simp_rw [hCDm, hDz]
    by_cases h1 : 5 ≤ j.val ∧ j.val < 10
    · simp only [h1, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 5, by omega⟩]
      · have heq : (⟨5 + (⟨j.val - 5, by omega⟩ : Fin 5).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨5 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 5 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h1, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨5 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 5 + i.val = j.val := congrArg Fin.val h
        exact h1 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hg2 : CD (polyG2 zVars) =
      if h2 : 10 ≤ j.val ∧ j.val < 29 then MvPolynomial.monomial (toExp (g2Mons ⟨j.val - 10, by omega⟩)) 1 else 0 := by
    unfold polyG2
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h2 : 10 ≤ j.val ∧ j.val < 29
    · simp only [h2, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 10, by omega⟩]
      · have heq : (⟨10 + (⟨j.val - 10, by omega⟩ : Fin 19).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨10 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 10 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h2, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨10 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 10 + i.val = j.val := congrArg Fin.val h
        exact h2 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hA : CD (polyA zVars) =
      if h3 : 29 ≤ j.val ∧ j.val < 37 then MvPolynomial.monomial (toExp (AMons ⟨j.val - 29, by omega⟩)) 1 else 0 := by
    unfold polyA
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h3 : 29 ≤ j.val ∧ j.val < 37
    · simp only [h3, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 29, by omega⟩]
      · have heq : (⟨29 + (⟨j.val - 29, by omega⟩ : Fin 8).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨29 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 29 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h3, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨29 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 29 + i.val = j.val := congrArg Fin.val h
        exact h3 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hB : CD (polyB zVars) =
      if h4 : 37 ≤ j.val then MvPolynomial.monomial (toExp (BMons ⟨j.val - 37, by omega⟩)) 1 else 0 := by
    unfold polyB
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h4 : 37 ≤ j.val
    · simp only [h4, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 37, by omega⟩]
      · have heq : (⟨37 + (⟨j.val - 37, by omega⟩ : Fin 8).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨37 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 37 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h4, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨37 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 37 + i.val = j.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte, map_zero]
  have hCD : CD (psiPoly zVars) = psiJacCol zVars j := by
    unfold psiPoly psiJacCol
    rw [map_sub, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.leibniz_pow, hQ1, hQ2, hg2, hA, hB]
    generalize polyQ1 zVars = q1
    generalize polyQ2 zVars = q2
    generalize polyG2 zVars = g2
    generalize polyA zVars = a
    generalize polyB zVars = b
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases h0 : j.val < 5
    · have h1 : ¬ (5 ≤ j.val ∧ j.val < 10) := by omega
      have h2 : ¬ (10 ≤ j.val ∧ j.val < 29) := by omega
      have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
      have h4 : ¬ (37 ≤ j.val) := by omega
      simp only [h0, h1, h2, h3, h4, ↓reduceDIte, mul_zero, add_zero, sub_zero,
        MvPolynomial.smul_eq_C_mul]
      simp only [map_ofNat]
      ring
    · by_cases h1' : j.val < 10
      · have h1 : 5 ≤ j.val ∧ j.val < 10 := ⟨by omega, h1'⟩
        have h2 : ¬ (10 ≤ j.val ∧ j.val < 29) := by omega
        have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
        have h4 : ¬ (37 ≤ j.val) := by omega
        simp only [h0, h1', h1, and_self, h2, h3, h4, ↓reduceDIte, mul_zero, add_zero, zero_add, sub_zero]
      · by_cases h2' : j.val < 29
        · have h2 : 10 ≤ j.val ∧ j.val < 29 := ⟨by omega, h2'⟩
          have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
          have h4 : ¬ (37 ≤ j.val) := by omega
          simp only [h0, h1', h2', h2, and_self, and_false, h3, h4, ↓reduceDIte, mul_zero, add_zero, zero_add, sub_zero]
        · by_cases h3' : j.val < 37
          · have h3 : 29 ≤ j.val ∧ j.val < 37 := ⟨by omega, h3'⟩
            have h4 : ¬ (37 ≤ j.val) := by omega
            simp only [h0, h1', h2', h3', h3, and_self, and_false, h4, ↓reduceDIte, mul_zero, add_zero,
              zero_add, sub_zero, MvPolynomial.smul_eq_C_mul]
            simp only [map_ofNat]
            ring
          · have h4 : 37 ≤ j.val := by omega
            simp only [h0, h1', h2', h3', h4, and_false, ↓reduceDIte, mul_zero, add_zero,
              MvPolynomial.smul_eq_C_mul]
            simp only [map_neg, map_ofNat]
            ring
  calc
    MvPolynomial.pderiv j (psiCoordPoly ℂ e)
      = D ((psiPoly zVars).coeff (toExp (E44 e))) := rfl
    _ = (CD (psiPoly zVars)).coeff (toExp (E44 e)) :=
      (FptSymbols.coefficientDerivation_coeff D (psiPoly zVars) (toExp (E44 e))).symm
    _ = (psiJacCol zVars j).coeff (toExp (E44 e)) := by rw [hCD]
    _ = psiJac zVars e j := rfl

/-- `psiPullback ℂ : ℂ[t_0..t_43] →ₐ[ℂ] ℂ[z_0..z_44]` is injective (dominant norm-contact map!). -/
theorem psiPullback_injective : Function.Injective (psiPullback ℂ) := by
  refine mvPolynomial_aeval_injective_of_jac_det_ne_zero (psiCoordPoly ℂ) pivCols
    (fun j => (seedZ j : ℂ)) ?_
  have hmat : (Matrix.of fun i j : Fin 44 =>
      MvPolynomial.eval (fun k => (seedZ k : ℂ))
        (MvPolynomial.pderiv (pivCols j) (psiCoordPoly ℂ i))) =
      (psiJac (fun k => (seedZ k : ℂ))).submatrix id pivCols := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, pderiv_psiCoordPoly_eq_psiJac]
    exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
  rw [hmat]
  exact seed_jac_sub_det_ne_zero_field ℂ

theorem psiPullbackExt_injective : Function.Injective psiPullbackExt := by
  let pivExt : Fin 45 → Fin 45 := Fin.cons ⟨43, by omega⟩ pivCols
  refine mvPolynomial_aeval_injective_of_jac_det_ne_zero psiCoordExt pivExt
    (fun j => (seedZ j : ℂ)) ?_
  let M : Matrix (Fin 45) (Fin 45) ℂ := Matrix.of fun i j =>
    MvPolynomial.eval (fun k => (seedZ k : ℂ)) (MvPolynomial.pderiv (pivExt j) (psiCoordExt i))
  have hrow0 : ∀ j : Fin 45, M 0 j = if j = 0 then 1 else 0 := by
    intro j
    simp only [M, Matrix.of_apply, psiCoordExt, Fin.cons_zero]
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte, pivExt, Fin.cons_zero, MvPolynomial.pderiv_X_self, map_one]
    | succ j' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, pivExt, Fin.cons_succ]
      rw [MvPolynomial.pderiv_X_of_ne (pivCols_ne_43 j').symm, map_zero]
  have hdet_eq : M.det = ((psiJac (fun k => (seedZ k : ℂ))).submatrix id pivCols).det := by
    rw [Matrix.det_succ_row_zero M]
    rw [Finset.sum_eq_single 0]
    · rw [hrow0 0, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      simp only [Fin.val_zero, pow_zero, one_mul]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M, Matrix.of_apply, psiCoordExt,
        pivExt, Fin.cons_succ, id_eq, pderiv_psiCoordPoly_eq_psiJac]
      exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
    · intro j _ hj
      simp only [hrow0 j, hj, ↓reduceIte, mul_zero, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdet_eq]
  exact seed_jac_sub_det_ne_zero_field ℂ

theorem psiSubmonoid_le_nonZeroDivisors : psiSubmonoid ≤ nonZeroDivisors ZPoly := by
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact hp (psiPullback_injective (h0.trans (map_zero _).symm))

end FptNormContactMap

end

theorem solution : FptNormContactMap.Dominant1Bundle where
  psiPoly_eq_sum_E44 := fun {_} _ z => FptNormContactMap.psiPoly_eq_sum_E44 z
  map_universalH_psiPullback := FptNormContactMap.map_universalH_psiPullback
  pderiv_psiCoordPoly_eq_psiJac := FptNormContactMap.pderiv_psiCoordPoly_eq_psiJac
  psiPullback_injective := FptNormContactMap.psiPullback_injective
  psiPullbackExt_injective := FptNormContactMap.psiPullbackExt_injective
  psiSubmonoid_le_nonZeroDivisors := FptNormContactMap.psiSubmonoid_le_nonZeroDivisors
