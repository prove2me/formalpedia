-- Prove2me | solution 1 for RobustLindbladLearn.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:14.22322+00:00
-- url     : https://prove2.me/submissions/7e92123d-4de4-43ea-94b9-3c0f2c9896e3

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators Matrix ComplexOrder Classical

namespace L21Aux

open LindbladTolerant.Testing RobustLindbladLearn

variable {n : ℕ}

lemma lr_add_left (A B C : MOp n) : lr (A + B) C = lr A C + lr B C := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, add_mul]

lemma lr_add_right (A B C : MOp n) : lr C (A + B) = lr C A + lr C B := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, mul_add]

lemma lr_smul_left (c : ℂ) (A C : MOp n) : lr (c • A) C = c • lr A C := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma lr_smul_right (c : ℂ) (A C : MOp n) : lr C (c • A) = c • lr C A := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul]; ring

lemma lr_zero_left (C : MOp n) : lr (0 : MOp n) C = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma lr_zero_right (C : MOp n) : lr C (0 : MOp n) = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma hamSuper_add (A B : MOp n) : hamSuper (A + B) = hamSuper A + hamSuper B := by
  unfold hamSuper
  rw [lr_add_left, lr_add_right, ← smul_add]
  congr 1
  abel

lemma hamSuper_smul (c : ℂ) (A : MOp n) : hamSuper (c • A) = c • hamSuper A := by
  unfold hamSuper
  rw [lr_smul_left, lr_smul_right, ← smul_sub, smul_comm]

lemma hamSuper_zero : hamSuper (0 : MOp n) = 0 := by
  unfold hamSuper
  rw [lr_zero_left, lr_zero_right, sub_zero, smul_zero]

lemma hamSuper_sum (s : Finset (Pauli n)) (c : Pauli n → ℂ) :
    hamSuper (∑ P ∈ s, c P • pm P) = ∑ P ∈ s, c P • hamSuper (pm P) := by
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, hamSuper_smul, ih]


lemma hamSuper_finsum {ι : Type} (s : Finset ι) (f : ι → MOp n) :
    hamSuper (∑ i ∈ s, f i) = ∑ i ∈ s, hamSuper (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, ih]

lemma lr_sum_left {ι : Type} (s : Finset ι) (f : ι → MOp n) (C : MOp n) :
    lr (∑ i ∈ s, f i) C = ∑ i ∈ s, lr (f i) C := by
  induction s using Finset.induction_on with
  | empty => simp [lr_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lr_add_left, ih]

lemma lr_sum_right {ι : Type} (s : Finset ι) (f : ι → MOp n) (C : MOp n) :
    lr C (∑ i ∈ s, f i) = ∑ i ∈ s, lr C (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [lr_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lr_add_right, ih]

/-! ### Pauli matrices are Hermitian -/

lemma onePauli_herm (a : Fin 4) (x y : Bool) : star (onePauli a y x) = onePauli a x y := by
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli]

lemma pm_herm (P : Pauli n) : (pm P)ᴴ = pm P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pm, pauliMatrix, star_prod, onePauli_herm]

/-! ### The dissipator of a single jump operator -/

lemma diss_expand (S : Finset (Pauli n)) (ℓ : Pauli n → ℂ) :
    lr (∑ P ∈ S, ℓ P • pm P) (∑ P ∈ S, ℓ P • pm P)ᴴ -
        (1 / 2 : ℂ) • (lr ((∑ P ∈ S, ℓ P • pm P)ᴴ * ∑ P ∈ S, ℓ P • pm P) 1 +
          lr 1 ((∑ P ∈ S, ℓ P • pm P)ᴴ * ∑ P ∈ S, ℓ P • pm P)) =
      ∑ P ∈ S, ∑ Q ∈ S, (ℓ P * star (ℓ Q)) • dissBasis P Q := by
  have hH : (∑ P ∈ S, ℓ P • pm P)ᴴ = ∑ Q ∈ S, star (ℓ Q) • pm Q := by
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Matrix.conjTranspose_smul, pm_herm]
  have hM : (∑ Q ∈ S, star (ℓ Q) • pm Q) * (∑ P ∈ S, ℓ P • pm P) =
      ∑ P ∈ S, ∑ Q ∈ S, (ℓ P * star (ℓ Q)) • (pm Q * pm P) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro Q _
    rw [smul_mul_smul_comm, mul_comm (star (ℓ Q))]
  rw [hH, hM]
  unfold dissBasis
  simp only [lr_sum_left, lr_sum_right, lr_smul_left, lr_smul_right, smul_sub, smul_add,
    Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x x_1 => (star (ℓ x) * ℓ x_1) • lr (pm x_1) (pm x))]
  congr 1
  · apply Finset.sum_congr rfl; intro P _; apply Finset.sum_congr rfl; intro Q _; rw [mul_comm]
  · congr 1 <;>
    (apply Finset.sum_congr rfl; intro P _; apply Finset.sum_congr rfl; intro Q _; rw [mul_comm])

/-! ### Existence of the Pauli form -/

lemma sum_restrict {M : Type} [AddCommMonoid M] {S F : Finset (Pauli n)} (hSF : S ⊆ F)
    (g : Pauli n → M) : ∑ P ∈ S, g P = ∑ P ∈ F, if P ∈ S then g P else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSF]

lemma sum2_restrict {M : Type} [AddCommMonoid M] {S F : Finset (Pauli n)} (hSF : S ⊆ F)
    (g : Pauli n → Pauli n → M) :
    ∑ P ∈ S, ∑ Q ∈ S, g P Q = ∑ P ∈ F, ∑ Q ∈ F, if P ∈ S ∧ Q ∈ S then g P Q else 0 := by
  rw [sum_restrict hSF]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hP : P ∈ S
  · rw [if_pos hP, sum_restrict hSF]
    apply Finset.sum_congr rfl
    intro Q _
    by_cases hQ : Q ∈ S
    · rw [if_pos hQ, if_pos ⟨hP, hQ⟩]
    · rw [if_neg hQ, if_neg (fun h => hQ h.2)]
  · rw [if_neg hP]
    symm
    apply Finset.sum_eq_zero
    intro Q _
    rw [if_neg (fun h => hP h.1)]

lemma paulisOnNI_subset (e : Finset (Fin n)) :
    paulisOnNI e ⊆ Finset.univ.filter (fun P : Pauli n => P ≠ 0) := by
  intro P hP
  simp only [paulisOnNI, Finset.mem_filter] at hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hP.2

theorem existence (k : ℕ) (D : Decomp n) : genK k D = genHG (hamCoeffs k D, kossak k D) := by
  unfold genK Decomp.term genHG termSuper
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← hamSuper_finsum]
    congr 1
    unfold termHam hamCoeffs
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [sum_restrict (paulisOnNI_subset e)]
    apply Finset.sum_congr rfl
    intro P _
    split_ifs <;> simp
  · have h1 : ∀ e ∈ regions n k,
        (∑ a : Fin (D e).r, (lr (termJump e (D e) a) (termJump e (D e) a)ᴴ -
          (1 / 2 : ℂ) • (lr ((termJump e (D e) a)ᴴ * termJump e (D e) a) 1 +
            lr 1 ((termJump e (D e) a)ᴴ * termJump e (D e) a)))) =
        ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0),
            (if P ∈ paulisOnNI e ∧ Q ∈ paulisOnNI e then
              ∑ a : Fin (D e).r, (D e).jump a P * star ((D e).jump a Q) else 0) • dissBasis P Q := by
      intro e _
      have h2 : ∀ a : Fin (D e).r, (lr (termJump e (D e) a) (termJump e (D e) a)ᴴ -
          (1 / 2 : ℂ) • (lr ((termJump e (D e) a)ᴴ * termJump e (D e) a) 1 +
            lr 1 ((termJump e (D e) a)ᴴ * termJump e (D e) a))) =
          ∑ P ∈ paulisOnNI e, ∑ Q ∈ paulisOnNI e,
            ((D e).jump a P * star ((D e).jump a Q)) • dissBasis P Q := by
        intro a
        unfold termJump
        exact diss_expand (paulisOnNI e) ((D e).jump a)
      rw [Finset.sum_congr rfl (fun a _ => h2 a)]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun P _ => Finset.sum_comm)]
      simp only [← Finset.sum_smul]
      rw [sum2_restrict (paulisOnNI_subset e)]
      apply Finset.sum_congr rfl
      intro P _
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    unfold kossak
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Finset.sum_smul]

/-! ### Orthogonality -/

/-- Frobenius pairing of matrices. -/
noncomputable def fr (X Y : MOp n) : ℂ := ∑ i, ∑ r, star (X i r) * Y i r

/-- Frobenius pairing of superoperators. -/
noncomputable def ip (g h : SOp n) : ℂ := ∑ ij, ∑ rs, star (g ij rs) * h ij rs

lemma onePauli_orth (a c : Fin 4) :
    ∑ x : Bool, ∑ y : Bool, star (onePauli a x y) * onePauli c x y = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [onePauli, Fintype.sum_bool] <;> ring_nf <;> simp

lemma fr_pauli (A C : Pauli n) : fr (pm A) (pm C) = if A = C then (2 : ℂ) ^ n else 0 := by
  unfold fr
  simp only [pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h : (∑ i : Qubits n, ∑ r : Qubits n, ∏ t, star (onePauli (A t) (i t) (r t)) * onePauli (C t) (i t) (r t)) =
      ∏ t, ∑ x : Bool, ∑ y : Bool, star (onePauli (A t) x y) * onePauli (C t) x y := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h]
  simp only [onePauli_orth]
  by_cases hAC : A = C
  · subst hAC
    simp
  · rw [if_neg hAC]
    obtain ⟨t, ht⟩ : ∃ t, A t ≠ C t := by
      by_contra hc
      push Not at hc
      exact hAC (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])

lemma pm_zero : pm (0 : Pauli n) = 1 := by
  ext x y
  simp only [pm, pauliMatrix, Pi.zero_apply, Matrix.one_apply]
  have : ∀ t, onePauli 0 (x t) (y t) = if x t = y t then 1 else 0 := by
    intro t; simp [onePauli]
  simp only [this]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

lemma fr_one (A : Pauli n) (hA : A ≠ 0) : fr (pm A) 1 = 0 := by
  rw [← pm_zero, fr_pauli, if_neg hA]

lemma fr_one_one : fr (1 : MOp n) 1 = (2 : ℂ) ^ n := by
  rw [← pm_zero, fr_pauli, if_pos rfl]

lemma ip_lr (A B C D : MOp n) : ip (lr A B) (lr C D) = fr A C * fr B D := by
  have hR : fr A C * fr B D = ∑ a, ∑ b, ∑ c, ∑ d, star (A a b) * C a b * (star (B c d) * D c d) := by
    unfold fr
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
  rw [hR]
  unfold ip lr leftRight
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r2 _
  apply Finset.sum_congr rfl
  intro i2 _
  rw [star_mul']
  ring

lemma ip_add (g h₁ h₂ : SOp n) : ip g (h₁ + h₂) = ip g h₁ + ip g h₂ := by
  unfold ip
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_sub (g h₁ h₂ : SOp n) : ip g (h₁ - h₂) = ip g h₁ - ip g h₂ := by
  unfold ip
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma ip_smul (g h : SOp n) (c : ℂ) : ip g (c • h) = c * ip g h := by
  unfold ip
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma ip_sum {ι : Type} (g : SOp n) (s : Finset ι) (f : ι → SOp n) :
    ip g (∑ i ∈ s, f i) = ∑ i ∈ s, ip g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add, ih]

lemma ip_ham (A B : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) (H : MOp n) :
    ip (lr (pm A) (pm B)) (hamSuper H) = 0 := by
  unfold hamSuper
  rw [ip_smul, ip_sub, ip_lr, ip_lr, fr_one B hB, fr_one A hA]
  ring

lemma ip_diss (A B P Q : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) :
    ip (lr (pm A) (pm B)) (dissBasis P Q) = fr (pm A) (pm P) * fr (pm B) (pm Q) := by
  unfold dissBasis
  rw [ip_sub, ip_smul, ip_add, ip_lr, ip_lr, ip_lr, fr_one B hB, fr_one A hA]
  ring

lemma ip_ham1 (A P : Pauli n) (hA : A ≠ 0) :
    ip (lr (pm A) 1) (hamSuper (pm P)) = -Complex.I * (fr (pm A) (pm P) * (2 : ℂ) ^ n) := by
  unfold hamSuper
  rw [ip_smul, ip_sub, ip_lr, ip_lr, fr_one A hA, fr_one_one]
  ring

lemma genHG_sub (x x' : CoeffArray n) :
    genHG x - genHG x' =
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), (x.1 P - x'.1 P) • hamSuper (pm P) +
        ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), (x.2 P Q - x'.2 P Q) • dissBasis P Q := by
  unfold genHG
  rw [hamSuper_sum, hamSuper_sum]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel


lemma ip_genHG (x : CoeffArray n) (A B : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) :
    ip (lr (pm A) (pm B)) (genHG x) = (2 : ℂ) ^ n * (2 : ℂ) ^ n * x.2 A B := by
  unfold genHG
  rw [ip_add, ip_ham A B hA hB, zero_add, ip_sum]
  simp only [ip_sum, ip_smul, ip_diss A B _ _ hA hB, fr_pauli, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, if_pos hA, if_pos hB]
  ring

theorem uniqueness (x x' : CoeffArray n) (h : genHG x = genHG x') :
    (∀ P : Pauli n, P ≠ 0 → x.1 P = x'.1 P) ∧
      ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q := by
  have hc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG : ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q := by
    intro P Q hP hQ
    have := congrArg (ip (lr (pm P) (pm Q))) h
    rw [ip_genHG x P Q hP hQ, ip_genHG x' P Q hP hQ] at this
    have hcc : (2 : ℂ) ^ n * (2 : ℂ) ^ n ≠ 0 := mul_ne_zero hc hc
    exact mul_left_cancel₀ hcc this
  refine ⟨?_, hG⟩
  intro A hA
  have h0 : genHG x - genHG x' = 0 := sub_eq_zero.mpr h
  rw [genHG_sub] at h0
  have hdiss : ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), (x.2 P Q - x'.2 P Q) • dissBasis P Q = 0 := by
    apply Finset.sum_eq_zero
    intro P hP
    apply Finset.sum_eq_zero
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    rw [hG P Q hP hQ, sub_self, zero_smul]
  rw [hdiss, add_zero] at h0
  have := congrArg (ip (lr (pm A) 1)) h0
  rw [ip_sum] at this
  simp only [ip_smul, ip_ham1 A _ hA, fr_pauli, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, if_pos hA] at this
  have hz : ip (lr (pm A) 1) (0 : SOp n) = 0 := by simp [ip]
  rw [hz] at this
  have hne : -Complex.I * ((2 : ℂ) ^ n * (2 : ℂ) ^ n) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (mul_ne_zero hc hc)
  have h3 : (x.1 A - x'.1 A) * (-Complex.I * ((2 : ℂ) ^ n * (2 : ℂ) ^ n)) = 0 := by
    linear_combination this
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact sub_eq_zero.mp h4
  · exact absurd h4 hne

/-! ### Locality and counting -/

theorem locality (k : ℕ) (D : Decomp n) (P Q : Pauli n) (h : k < (suppPair P Q).card) :
    kossak k D P Q = 0 := by
  unfold kossak
  apply Finset.sum_eq_zero
  intro e he
  rw [if_neg]
  rintro ⟨hP, hQ⟩
  simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
  have hsub : suppPair P Q ⊆ e := Finset.union_subset hP.1 hQ.1
  have := Finset.card_le_card hsub
  omega

lemma support_nonempty' (P : Pauli n) (hP : P ≠ 0) : (support P).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hP
  funext i
  by_contra hi
  have hi' : P i ≠ 0 := by simpa using hi
  have : i ∈ support P := by simp [support, hi']
  rw [h] at this
  simp at this

/-- The admissible supports. -/
def supps (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ k)

lemma card_supps (n k : ℕ) : ((supps n k).card : ℝ) ≤ k * (n : ℝ) ^ k := by
  have hsub : supps n k ⊆ (Finset.Icc 1 k).biUnion
      (fun w => Finset.powersetCard w (Finset.univ : Finset (Fin n))) := by
    intro S hS
    simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨S.card, ⟨Finset.card_pos.mpr hS.1, hS.2⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 k)
    (t := fun w => Finset.powersetCard w (Finset.univ : Finset (Fin n)))
  have h3 : ∑ w ∈ Finset.Icc 1 k, (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card ≤
      ∑ _w ∈ Finset.Icc 1 k, n ^ k := by
    apply Finset.sum_le_sum
    intro w hw
    simp only [Finset.mem_Icc] at hw
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine (Nat.choose_le_pow n w).trans ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [zero_pow (by omega), zero_pow (by omega)]
    · exact Nat.pow_le_pow_right hn hw.2
  have h4 : ((supps n k).card : ℕ) ≤ k * n ^ k := by
    have := h1.trans (h2.trans h3)
    simpa using this
  exact_mod_cast h4

lemma card_ham_le (k : ℕ) (D : Decomp n) :
    (Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ hamCoeffs k D P ≠ 0)).card ≤
      (supps n k).card * 4 ^ k := by
  have hsub : Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ hamCoeffs k D P ≠ 0) ⊆
      (supps n k).biUnion (fun S => Finset.univ.filter (fun P : Pauli n => support P ⊆ S)) := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨hP0, hPh⟩ := hP
    have : ∃ e ∈ regions n k, P ∈ paulisOnNI e := by
      by_contra hc
      push Not at hc
      apply hPh
      unfold hamCoeffs
      apply Finset.sum_eq_zero
      intro e he
      rw [if_neg (hc e he)]
    obtain ⟨e, he, hPe⟩ := this
    simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hPe
    simp only [Finset.mem_biUnion, supps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨support P, ⟨support_nonempty' P hP0, (Finset.card_le_card hPe.1).trans he⟩, le_rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro S hS
  simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hinj := Finset.card_le_card_of_injOn (fun P : Pauli n => fun i : S => P i)
    (s := Finset.univ.filter (fun P : Pauli n => support P ⊆ S))
    (t := (Finset.univ : Finset (S → Fin 4))) (fun _ _ => by simp) ?_
  · refine hinj.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) hS.2
  · intro P hP P' hP' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hP'
    funext i
    by_cases hi : i ∈ S
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : P i = 0 := by
        by_contra hc; exact hi (hP (by simp [support, hc]))
      have h2 : P' i = 0 := by
        by_contra hc; exact hi (hP' (by simp [support, hc]))
      rw [h1, h2]

lemma card_kossak_le (k : ℕ) (D : Decomp n) :
    (Finset.univ.filter (fun v : Pauli n × Pauli n =>
      v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ kossak k D v.1 v.2 ≠ 0)).card ≤ (supps n k).card * 16 ^ k := by
  have hsub : Finset.univ.filter (fun v : Pauli n × Pauli n =>
      v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ kossak k D v.1 v.2 ≠ 0) ⊆
      (supps n k).biUnion (fun S => Finset.univ.filter
        (fun v : Pauli n × Pauli n => suppPair v.1 v.2 ⊆ S)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨h1, _, h3⟩ := hv
    have hk : (suppPair v.1 v.2).card ≤ k := by
      by_contra hc
      exact h3 (locality k D v.1 v.2 (by omega))
    simp only [Finset.mem_biUnion, supps, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨suppPair v.1 v.2, ⟨?_, hk⟩, le_rfl⟩
    obtain ⟨i, hi⟩ := support_nonempty' v.1 h1
    exact ⟨i, Finset.mem_union_left _ hi⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro S hS
  simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hinj := Finset.card_le_card_of_injOn
    (fun v : Pauli n × Pauli n => fun i : S => (v.1 i, v.2 i))
    (s := Finset.univ.filter (fun v : Pauli n × Pauli n => suppPair v.1 v.2 ⊆ S))
    (t := (Finset.univ : Finset (S → Fin 4 × Fin 4))) (fun _ _ => by simp) ?_
  · refine hinj.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    rw [show (4 * 4 : ℕ) = 16 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hS.2
  · intro v hv v' hv' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
    have hsupp : ∀ (w : Pauli n × Pauli n), suppPair w.1 w.2 ⊆ S → ∀ i, i ∉ S → w.1 i = 0 ∧ w.2 i = 0 := by
      intro w hw i hi
      constructor
      · by_contra hc; exact hi (hw (Finset.mem_union_left _ (by simp [support, hc])))
      · by_contra hc; exact hi (hw (Finset.mem_union_right _ (by simp [support, hc])))
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ S
      · exact congrArg Prod.fst (congrFun heq ⟨i, hi⟩)
      · rw [(hsupp v hv i hi).1, (hsupp v' hv' i hi).1]
    · funext i
      by_cases hi : i ∈ S
      · exact congrArg Prod.snd (congrFun heq ⟨i, hi⟩)
      · rw [(hsupp v hv i hi).2, (hsupp v' hv' i hi).2]

end L21Aux

open L21Aux in
/-- Lemma 2.1 (arXiv:2606.23652v2, pp. 9–10). -/
theorem solution (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : RobustLindbladLearn.Decomp n),
      RobustLindbladLearn.genK k D =
          RobustLindbladLearn.genHG (RobustLindbladLearn.hamCoeffs k D, RobustLindbladLearn.kossak k D) ∧
      (∀ x x' : RobustLindbladLearn.CoeffArray n,
        RobustLindbladLearn.genHG x = RobustLindbladLearn.genHG x' →
        (∀ P : LindbladTolerant.Testing.Pauli n, P ≠ 0 → x.1 P = x'.1 P) ∧
        ∀ P Q : LindbladTolerant.Testing.Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q) ∧
      (∀ P Q : LindbladTolerant.Testing.Pauli n, k < (RobustLindbladLearn.suppPair P Q).card →
        RobustLindbladLearn.kossak k D P Q = 0) ∧
      (((Finset.univ.filter (fun P : LindbladTolerant.Testing.Pauli n =>
            P ≠ 0 ∧ RobustLindbladLearn.hamCoeffs k D P ≠ 0)).card +
        (Finset.univ.filter (fun v : LindbladTolerant.Testing.Pauli n × LindbladTolerant.Testing.Pauli n =>
          v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ RobustLindbladLearn.kossak k D v.1 v.2 ≠ 0)).card : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ k := by
  refine ⟨k * (4 ^ k + 16 ^ k) + 1, by positivity, ?_⟩
  intro n D
  refine ⟨existence k D, fun x x' h => uniqueness x x' h, fun P Q h => locality k D P Q h, ?_⟩
  have h1 := card_ham_le k D
  have h2 := card_kossak_le k D
  have h3 := card_supps n k
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  have e1 : ((Finset.univ.filter (fun P : LindbladTolerant.Testing.Pauli n =>
        P ≠ 0 ∧ RobustLindbladLearn.hamCoeffs k D P ≠ 0)).card : ℝ) ≤ (supps n k).card * 4 ^ k := by
    exact_mod_cast h1
  have e2 : ((Finset.univ.filter (fun v : LindbladTolerant.Testing.Pauli n × LindbladTolerant.Testing.Pauli n =>
        v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ RobustLindbladLearn.kossak k D v.1 v.2 ≠ 0)).card : ℝ) ≤
      (supps n k).card * 16 ^ k := by
    exact_mod_cast h2
  push_cast
  have h4 : ((supps n k).card : ℝ) * 4 ^ k + (supps n k).card * 16 ^ k ≤
      (k * (n : ℝ) ^ k) * (4 ^ k + 16 ^ k) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith
