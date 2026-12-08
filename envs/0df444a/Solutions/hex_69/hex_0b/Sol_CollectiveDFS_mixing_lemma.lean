-- Prove2me | solution 1 for CollectiveDFS.mixing_lemma
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:29:45.079474+00:00
-- url     : https://prove2.me/submissions/a8f014c7-c4ec-4ab8-9daf-2009c20640de

import Mathlib

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix

namespace MixingLemmaAux

private def suLie (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LieSubalgebra ℝ (Matrix ι ι ℂ) where
  carrier := {M | Mᴴ = -M ∧ M.trace = 0}
  add_mem' := by
    rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
    exact ⟨by rw [Matrix.conjTranspose_add, hM1, hN1, neg_add],
      by rw [Matrix.trace_add, hM2, hN2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro r M ⟨hM1, hM2⟩
    have hsmul : (r • M : Matrix ι ι ℂ) = (r : ℂ) • M := by
      ext i j; simp [Complex.real_smul]
    refine ⟨?_, ?_⟩
    · change (r • M)ᴴ = -(r • M)
      rw [hsmul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM1, smul_neg]
    · change (r • M).trace = 0
      rw [hsmul, Matrix.trace_smul, hM2, smul_zero]
  lie_mem' := by
    rintro M N ⟨hM1, _⟩ ⟨hN1, _⟩
    refine ⟨?_, ?_⟩
    · change (M * N - N * M)ᴴ = -(M * N - N * M)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hM1, hN1, neg_mul_neg, neg_mul_neg, neg_sub]
    · change (M * N - N * M).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def iX {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Complex.I • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1)

private def iY {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Complex.I • (Complex.I • Matrix.single a b (1 : ℂ) - Complex.I • Matrix.single b a 1)

private def iZ {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Complex.I • (Matrix.single a a (1 : ℂ) - Matrix.single b b 1)

private lemma iX_symm {ι : Type*} [DecidableEq ι] (a b : ι) : iX a b = iX b a := by
  simp [iX, add_comm]

private lemma iY_antisymm {ι : Type*} [DecidableEq ι] (a b : ι) : iY a b = -iY b a := by
  ext p q
  simp only [iY, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma iZ_antisymm {ι : Type*} [DecidableEq ι] (a b : ι) : iZ a b = -iZ b a := by
  ext p q
  simp only [iZ, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma iZ_trans {ι : Type*} [DecidableEq ι] (a b c : ι) : iZ a b = iZ a c - iZ b c := by
  ext p q
  simp only [iZ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma iY_eq {ι : Type*} [DecidableEq ι] (a b : ι) :
    iY a b = Matrix.single b a (1 : ℂ) - Matrix.single a b 1 := by
  ext p q
  simp only [iY, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  calc
    Complex.I * (Complex.I * Matrix.single a b 1 p q - Complex.I * Matrix.single b a 1 p q)
        = (Complex.I * Complex.I) * (Matrix.single a b 1 p q - Matrix.single b a 1 p q) := by ring
    _ = Matrix.single b a 1 p q - Matrix.single a b 1 p q := by rw [Complex.I_mul_I]; ring

private lemma lie_iX_iX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅iX a k, iX b k⁆ = iY a b := by
  change iX a k * iX b k - iX b k * iX a k = iY a b
  have h1 : (Matrix.single a k (1 : ℂ) + Matrix.single k a 1) *
      (Matrix.single b k (1 : ℂ) + Matrix.single k b 1) = Matrix.single a b 1 := by
    simp [add_mul, mul_add, hab, hak, hbk.symm]
  have h2 : (Matrix.single b k (1 : ℂ) + Matrix.single k b 1) *
      (Matrix.single a k (1 : ℂ) + Matrix.single k a 1) = Matrix.single b a 1 := by
    simp [add_mul, mul_add, hab.symm, hbk, hak.symm]
  rw [iY_eq, iX, iX, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, h1, h2, Complex.I_mul_I, neg_one_smul, neg_one_smul]
  abel

private lemma lie_iX_iY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅iX a k, iY b k⁆ = iX a b := by
  change iX a k * iY b k - iY b k * iX a k = iX a b
  rw [iY_eq]
  have h1 : (Matrix.single a k (1 : ℂ) + Matrix.single k a 1) *
      (Matrix.single k b (1 : ℂ) - Matrix.single b k 1) = Matrix.single a b 1 := by
    simp [add_mul, mul_sub, hab, hak, hbk.symm]
  have h2 : (Matrix.single k b (1 : ℂ) - Matrix.single b k 1) *
      (Matrix.single a k (1 : ℂ) + Matrix.single k a 1) = -Matrix.single b a 1 := by
    simp [sub_mul, mul_add, hab.symm, hbk, hak.symm]
  rw [iX, Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_neg, sub_neg_eq_add, ← smul_add, iX]

private lemma single_conjTranspose {ι : Type*} [DecidableEq ι] (a b : ι) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]

private lemma trace_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (c : ℂ) :
    (Matrix.single a b c).trace = if a = b then c else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.single, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hab

private lemma iX_mem_su {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    iX a b ∈ suLie ι := by
  refine ⟨?_, ?_⟩
  · change (Complex.I • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, single_conjTranspose,
      single_conjTranspose, add_comm, Complex.star_def, Complex.conj_I, neg_smul]
    rfl
  · rw [iX, Matrix.trace_smul, Matrix.trace_add, trace_single_eq, trace_single_eq,
      if_neg hab, if_neg hab.symm, add_zero, smul_zero]

private lemma iY_mem_su {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    iY a b ∈ suLie ι := by
  refine ⟨?_, ?_⟩
  · rw [iY_eq, Matrix.conjTranspose_sub, single_conjTranspose, single_conjTranspose, neg_sub]
  · rw [iY_eq, Matrix.trace_sub, trace_single_eq, trace_single_eq,
      if_neg hab.symm, if_neg hab, sub_self]

private lemma iZ_mem_su {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    iZ a b ∈ suLie ι := by
  refine ⟨?_, ?_⟩
  · change (Complex.I • (Matrix.single a a (1 : ℂ) - Matrix.single b b 1))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, single_conjTranspose,
      single_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul]
    rfl
  · rw [iZ, Matrix.trace_smul, Matrix.trace_sub, trace_single_eq, trace_single_eq,
      if_pos rfl, if_pos rfl, sub_self, smul_zero]

private lemma all_gen_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    let L := LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
      {M | ∃ i ∈ S, ∃ j ∉ S, M = iX i j ∨ M = iY i j ∨ M = iZ i j}
    (∀ a b : ι, a ≠ b → iX a b ∈ L) ∧
    (∀ a b : ι, a ≠ b → iY a b ∈ L) ∧
    (∀ a b : ι, iZ a b ∈ L) := by
  intro L
  have hgenX : ∀ i ∈ S, ∀ j ∉ S, iX i j ∈ L := fun i hi j hj =>
    LieSubalgebra.subset_lieSpan ⟨i, hi, j, hj, Or.inl rfl⟩
  have hgenY : ∀ i ∈ S, ∀ j ∉ S, iY i j ∈ L := fun i hi j hj =>
    LieSubalgebra.subset_lieSpan ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
  have hgenZ : ∀ i ∈ S, ∀ j ∉ S, iZ i j ∈ L := fun i hi j hj =>
    LieSubalgebra.subset_lieSpan ⟨i, hi, j, hj, Or.inr (Or.inr rfl)⟩
  have hcrossX : ∀ a b : ι, (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) → iX a b ∈ L := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hgenX a ha b hb
    · rw [iX_symm]; exact hgenX b hb a ha
  have hcrossY : ∀ a b : ι, (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) → iY a b ∈ L := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hgenY a ha b hb
    · rw [iY_antisymm]; exact L.neg_mem (hgenY b hb a ha)
  have hcrossZ : ∀ a b : ι, (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) → iZ a b ∈ L := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hgenZ a ha b hb
    · rw [iZ_antisymm]; exact L.neg_mem (hgenZ b hb a ha)
  have hX : ∀ a b : ι, a ≠ b → iX a b ∈ L := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · obtain ⟨k, hk⟩ := hSc
      have hak : a ≠ k := fun h => hk (h ▸ ha)
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      rw [← lie_iX_iY a b k hab hak hbk]
      exact L.lie_mem (hcrossX a k (Or.inl ⟨ha, hk⟩)) (hcrossY b k (Or.inl ⟨hb, hk⟩))
    · exact hcrossX a b (Or.inl ⟨ha, hb⟩)
    · exact hcrossX a b (Or.inr ⟨ha, hb⟩)
    · obtain ⟨k, hk⟩ := hS
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      have hbk : b ≠ k := fun h => hb (h ▸ hk)
      rw [← lie_iX_iY a b k hab hak hbk]
      exact L.lie_mem (hcrossX a k (Or.inr ⟨ha, hk⟩)) (hcrossY b k (Or.inr ⟨hb, hk⟩))
  have hY : ∀ a b : ι, a ≠ b → iY a b ∈ L := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · obtain ⟨k, hk⟩ := hSc
      have hak : a ≠ k := fun h => hk (h ▸ ha)
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      rw [← lie_iX_iX a b k hab hak hbk]
      exact L.lie_mem (hcrossX a k (Or.inl ⟨ha, hk⟩)) (hcrossX b k (Or.inl ⟨hb, hk⟩))
    · exact hcrossY a b (Or.inl ⟨ha, hb⟩)
    · exact hcrossY a b (Or.inr ⟨ha, hb⟩)
    · obtain ⟨k, hk⟩ := hS
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      have hbk : b ≠ k := fun h => hb (h ▸ hk)
      rw [← lie_iX_iX a b k hab hak hbk]
      exact L.lie_mem (hcrossX a k (Or.inr ⟨ha, hk⟩)) (hcrossX b k (Or.inr ⟨hb, hk⟩))
  have hZ : ∀ a b : ι, iZ a b ∈ L := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · obtain ⟨k, hk⟩ := hSc
      rw [iZ_trans a b k]
      exact L.sub_mem (hcrossZ a k (Or.inl ⟨ha, hk⟩)) (hcrossZ b k (Or.inl ⟨hb, hk⟩))
    · exact hcrossZ a b (Or.inl ⟨ha, hb⟩)
    · exact hcrossZ a b (Or.inr ⟨ha, hb⟩)
    · obtain ⟨k, hk⟩ := hS
      rw [iZ_trans a b k]
      exact L.sub_mem (hcrossZ a k (Or.inr ⟨ha, hk⟩)) (hcrossZ b k (Or.inr ⟨hb, hk⟩))
  exact ⟨hX, hY, hZ⟩

private lemma hermitian_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (A : Matrix ι ι ℂ) (hH : A.IsHermitian) (hT : A.trace = 0) :
    Complex.I • A =
      (∑ a : ι, (A a a).re • iZ a i₀) +
      (1 / 2 : ℝ) • ∑ a : ι, ∑ b ∈ Finset.univ.filter (· ≠ a),
        ((A a b).re • iX a b + (A a b).im • iY a b) := by
  have hsum_re : ∑ a : ι, (A a a).re = 0 := by
    have h := congrArg Complex.re hT
    simpa [Matrix.trace, Matrix.diag] using h
  have hdiag_im : ∀ a : ι, (A a a).im = 0 := by
    intro a
    have h := congrFun (congrFun hH a) a
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have hoff_conj : ∀ a b : ι, A b a = starRingEnd ℂ (A a b) := by
    intro a b
    have h := congrFun (congrFun hH b) a
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Complex.real_smul]
  by_cases hpq : p = q
  · subst hpq
    have hoff0 :
        ∑ a : ι, ∑ b ∈ Finset.univ.filter (· ≠ a),
          ((A a b).re * (iX a b) p p + (A a b).im * (iY a b) p p) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a := (Finset.mem_filter.mp hb).2
      rw [iY_eq]
      simp only [iX, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single,
        Matrix.of_apply, smul_eq_mul]
      by_cases hpa : a = p
      · subst a; simp [hba]
      · simp [hpa]
    rw [hoff0, mul_zero, add_zero]
    have hdiag :
        ∑ a : ι, (A a a).re * (iZ a i₀) p p =
          Complex.I * (A p p).re - (if p = i₀ then Complex.I * ∑ a : ι, ((A a a).re : ℂ) else 0) := by
      have hsplit : ∀ a : ι, (A a a).re * (iZ a i₀) p p =
          (if a = p then Complex.I * (A a a).re else 0) -
          (if p = i₀ then Complex.I * (A a a).re else 0) := by
        intro a
        simp only [iZ, Matrix.smul_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
          smul_eq_mul]
        by_cases hap : a = p <;> by_cases hpi : p = i₀
        · subst a; subst hpi; simp
        · subst a; simp [hpi, Ne.symm hpi]; ring
        · subst hpi; simp [hap]; ring
        · simp [hap, hpi, Ne.symm hpi]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · simp
      · by_cases hpi : p = i₀
        · simp [hpi, Finset.mul_sum]
        · simp [hpi]
    rw [hdiag]
    have hsum_c : ∑ a : ι, ((A a a).re : ℂ) = 0 := by
      exact_mod_cast hsum_re
    rw [hsum_c, mul_zero, ite_self, sub_zero]
    have hApp : A p p = ((A p p).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hdiag_im p]
    exact congrArg (Complex.I * ·) hApp
  · have hdiag0 : ∑ a : ι, (A a a).re * (iZ a i₀) p q = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have h1 : (Matrix.single a a (1 : ℂ)) p q = 0 := by
        simp only [Matrix.single, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨rfl, h⟩; exact absurd h hpq
      have h2 : (Matrix.single i₀ i₀ (1 : ℂ)) p q = 0 := by
        simp only [Matrix.single, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨rfl, h⟩; exact absurd h hpq
      simp [iZ, h1, h2]
    rw [hdiag0, zero_add]
    have hterm : ∀ a : ι, ∑ b ∈ Finset.univ.filter (· ≠ a),
        ((A a b).re * (iX a b) p q + (A a b).im * (iY a b) p q) =
        if a = p then Complex.I * A p q else if a = q then Complex.I * A p q else 0 := by
      intro a
      have hqp : q ≠ p := fun h => hpq h.symm
      by_cases hap : a = p
      · subst a
        rw [if_pos rfl]
        rw [Finset.sum_eq_single q]
        · have h1 : (iX p q) p q = Complex.I := by simp [iX, Matrix.single, hqp]
          have h2 : (iY p q) p q = -1 := by
            rw [iY_eq]; simp [Matrix.single, hpq, hqp]
          rw [h1, h2]
          apply Complex.ext <;> simp
        · intro b _ hbq
          rw [iY_eq]
          simp [iX, Matrix.single, hpq, hqp, hbq]
        · intro hq
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩) hq
      · rw [if_neg hap]
        by_cases haq : a = q
        · subst a
          rw [if_pos rfl]
          rw [Finset.sum_eq_single p]
          · have h1 : (iX q p) p q = Complex.I := by simp [iX, Matrix.single, hpq, hqp]
            have h2 : (iY q p) p q = 1 := by
              rw [iY_eq]; simp [Matrix.single, hpq, hqp]
            rw [h1, h2, hoff_conj p q]
            apply Complex.ext <;> simp
          · intro b _ hbp
            rw [iY_eq]
            simp [iX, Matrix.single, hpq, hqp, hbp]
          · intro hp
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩) hp
        · rw [if_neg haq]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [iY_eq]
          simp [iX, Matrix.single, hap, haq]
    simp_rw [hterm]
    have hsum : ∑ a : ι, (if a = p then Complex.I * A p q else if a = q then Complex.I * A p q else 0) =
        Complex.I * A p q + Complex.I * A p q := by
      rw [Finset.sum_eq_add p q hpq]
      · simp [Ne.symm hpq]
      · intro a _ ha
        simp [ha.1, ha.2]
      · intro h; exact absurd (Finset.mem_univ p) h
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hsum]
    push_cast
    ring

end MixingLemmaAux

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ι) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (A : Matrix ι ι ℂ) :
    Complex.I • A ∈ LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
        {M | ∃ i ∈ S, ∃ j ∉ S,
          M = Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∨
          M = Complex.I • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) ∨
          M = Complex.I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)} ↔
      A.IsHermitian ∧ A.trace = 0 := by
  constructor
  · intro hmem
    have hle : LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
        {M | ∃ i ∈ S, ∃ j ∉ S,
          M = Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∨
          M = Complex.I • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) ∨
          M = Complex.I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)} ≤
        MixingLemmaAux.suLie ι := by
      rw [LieSubalgebra.lieSpan_le]
      rintro M ⟨i, hi, j, hj, rfl | rfl | rfl⟩
      · exact MixingLemmaAux.iX_mem_su i j (fun h => hj (h ▸ hi))
      · exact MixingLemmaAux.iY_mem_su i j (fun h => hj (h ▸ hi))
      · exact MixingLemmaAux.iZ_mem_su i j
    have ⟨hH, hT⟩ := hle hmem
    refine ⟨?_, ?_⟩
    · change Aᴴ = A
      have hH' : (-Complex.I) • Aᴴ = -(Complex.I • A) := by
        simpa [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I] using hH
      have hH'' : Complex.I • Aᴴ = Complex.I • A := by
        simpa [neg_smul] using hH'
      have := congrArg (fun M : Matrix ι ι ℂ => (-Complex.I) • M) hH''
      simpa [smul_smul, Complex.I_mul_I] using this
    · have hT' : Complex.I * A.trace = 0 := by
        simpa [Matrix.trace_smul] using hT
      exact (mul_eq_zero.mp hT').resolve_left Complex.I_ne_zero
  · rintro ⟨hH, hT⟩
    rcases hS with ⟨i₀, hi₀⟩
    obtain ⟨hX, hY, hZ⟩ := MixingLemmaAux.all_gen_mem S ⟨i₀, hi₀⟩ hSc
    set L := LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
      {M | ∃ i ∈ S, ∃ j ∉ S,
        M = MixingLemmaAux.iX i j ∨ M = MixingLemmaAux.iY i j ∨ M = MixingLemmaAux.iZ i j}
    change Complex.I • A ∈ L
    rw [MixingLemmaAux.hermitian_decomp i₀ A hH hT]
    refine L.add_mem ?_ ?_
    · exact L.toSubmodule.sum_mem fun a _ => L.smul_mem _ (hZ a i₀)
    · refine L.smul_mem _ (L.toSubmodule.sum_mem fun a _ => L.toSubmodule.sum_mem fun b hb => ?_)
      have hab : a ≠ b := Ne.symm (Finset.mem_filter.mp hb).2
      exact L.add_mem (L.smul_mem _ (hX a b hab)) (L.smul_mem _ (hY a b hab))
