-- Prove2me | solution 1 for ScroogeSRQC.Main.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:05:32.597543+00:00
-- url     : https://prove2.me/submissions/940cc1cb-5bcf-4a7c-9797-1aac649f796f

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

noncomputable section

open ScroogeSRQC.Main
open Matrix

namespace W3C

section Tens

variable {Q Q1 Q2 : Type} [Fintype Q] [DecidableEq Q] [Fintype Q1] [DecidableEq Q1]
  [Fintype Q2] [DecidableEq Q2]

def r1 (e : Q ≃ Q1 ⊕ Q2) (x : Q → Bool) : Q1 → Bool := fun q => x (e.symm (Sum.inl q))
def r2 (e : Q ≃ Q1 ⊕ Q2) (x : Q → Bool) : Q2 → Bool := fun q => x (e.symm (Sum.inr q))
def glue (e : Q ≃ Q1 ⊕ Q2) (a : Q1 → Bool) (b : Q2 → Bool) : Q → Bool := fun q => Sum.elim a b (e q)

@[simp] lemma r1_glue (e : Q ≃ Q1 ⊕ Q2) (a : Q1 → Bool) (b : Q2 → Bool) : r1 e (glue e a b) = a := by
  funext q; simp [r1, glue]
@[simp] lemma r2_glue (e : Q ≃ Q1 ⊕ Q2) (a : Q1 → Bool) (b : Q2 → Bool) : r2 e (glue e a b) = b := by
  funext q; simp [r2, glue]
@[simp] lemma glue_r (e : Q ≃ Q1 ⊕ Q2) (x : Q → Bool) : glue e (r1 e x) (r2 e x) = x := by
  funext q
  simp only [glue, r1, r2]
  cases h : e q with
  | inl q1 =>
    have : e.symm (Sum.inl q1) = q := by rw [← h]; simp
    simp [r1, this]
  | inr q2 =>
    have : e.symm (Sum.inr q2) = q := by rw [← h]; simp
    simp [r2, this]

def splitEquiv (e : Q ≃ Q1 ⊕ Q2) : (Q → Bool) ≃ (Q1 → Bool) × (Q2 → Bool) where
  toFun x := (r1 e x, r2 e x)
  invFun ab := glue e ab.1 ab.2
  left_inv x := glue_r e x
  right_inv ab := by simp

lemma sum_split (e : Q ≃ Q1 ⊕ Q2) (f : (Q → Bool) → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, f (glue e a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (splitEquiv e) _ _ (fun x => by simp [splitEquiv])

/-- Tensor product along the splitting `e`. -/
def tens (e : Q ≃ Q1 ⊕ Q2) (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ)
    (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun x y => A (r1 e x) (r1 e y) * B (r2 e x) (r2 e y)

lemma tens_mul (e : Q ≃ Q1 ⊕ Q2) (A C : Matrix (Q1 → Bool) (Q1 → Bool) ℂ)
    (B D : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) : tens e A B * tens e C D = tens e (A * C) (B * D) := by
  ext x y
  simp only [tens, mul_apply]
  rw [sum_split e]
  simp only [r1_glue, r2_glue]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma prod_split (e : Q ≃ Q1 ⊕ Q2) (f : Q → ℂ) :
    ∏ q, f q = (∏ q1, f (e.symm (Sum.inl q1))) * ∏ q2, f (e.symm (Sum.inr q2)) := by
  rw [← Fintype.prod_sum_type (fun s => f (e.symm s))]
  exact (Fintype.prod_equiv e.symm _ _ (fun s => rfl)).symm

lemma pauliStr_split (e : Q ≃ Q1 ⊕ Q2) (σ : Q → Fin 4) :
    pauliStr σ = tens e (pauliStr (fun q1 => σ (e.symm (Sum.inl q1))))
      (pauliStr (fun q2 => σ (e.symm (Sum.inr q2)))) := by
  ext x y
  simp only [pauliStr, tens, r1, r2]
  rw [prod_split e]

lemma tens_smul_right (e : Q ≃ Q1 ⊕ Q2) (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ)
    (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) (c : ℂ) : tens e A (c • B) = c • tens e A B := by
  ext x y; simp [tens]; ring

lemma tens_smul_left (e : Q ≃ Q1 ⊕ Q2) (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ)
    (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) (c : ℂ) : tens e (c • A) B = c • tens e A B := by
  ext x y; simp [tens]; ring

lemma signedPauli_split (e : Q ≃ Q1 ⊕ Q2) (s : Bool) (σ : Q → Fin 4) :
    signedPauli s σ = tens e (pauliStr (fun q1 => σ (e.symm (Sum.inl q1))))
      (signedPauli s (fun q2 => σ (e.symm (Sum.inr q2)))) := by
  unfold signedPauli
  rw [tens_smul_right, pauliStr_split e]

lemma tens_conjTranspose (e : Q ≃ Q1 ⊕ Q2) (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ)
    (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) : (tens e A B)ᴴ = tens e Aᴴ Bᴴ := by
  ext x y; simp [tens, conjTranspose_apply, mul_comm]

lemma tens_one (e : Q ≃ Q1 ⊕ Q2) :
    tens e (1 : Matrix (Q1 → Bool) (Q1 → Bool) ℂ) (1 : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) = 1 := by
  ext x y
  simp only [tens, one_apply]
  by_cases h : x = y
  · subst h; simp
  · have : ¬ (r1 e x = r1 e y ∧ r2 e x = r2 e y) := by
      rintro ⟨h1, h2⟩; apply h
      rw [← glue_r e x, ← glue_r e y, h1, h2]
    by_cases h1 : r1 e x = r1 e y
    · simp [h, h1, show ¬ r2 e x = r2 e y from fun h2 => this ⟨h1, h2⟩]
    · simp [h, h1]

end Tens


section Pauli

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def prodMat (A : Q → Matrix Bool Bool ℂ) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun x y => ∏ q, A q (x q) (y q)

lemma prodMat_mul (A B : Q → Matrix Bool Bool ℂ) :
    prodMat A * prodMat B = prodMat (fun q => A q * B q) := by
  ext x y
  simp only [prodMat, mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.prod_mul_distrib]

lemma prodMat_one : prodMat (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [prodMat, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ y q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma pauliStr_eq (σ : Q → Fin 4) : pauliStr σ = prodMat (fun q => pauli1 (σ q)) := rfl

lemma pauli1_sq (i : Fin 4) : pauli1 i * pauli1 i = 1 := by
  ext a b
  rw [mul_apply, Fintype.sum_bool]
  fin_cases i <;> cases a <;> cases b <;> simp [pauli1, one_apply]

lemma pauliStr_sq (σ : Q → Fin 4) : pauliStr σ * pauliStr σ = 1 := by
  rw [pauliStr_eq, prodMat_mul]
  simp only [pauli1_sq]
  exact prodMat_one

lemma signedPauli_sq (s : Bool) (σ : Q → Fin 4) : signedPauli s σ * signedPauli s σ = 1 := by
  unfold signedPauli
  rw [smul_mul_smul, pauliStr_sq]
  cases s <;> simp

lemma pauli1_z (a b : Bool) :
    pauli1 (if a then 3 else 0) * pauli1 (if b then 3 else 0) = pauli1 (if (a ^^ b) then 3 else 0) := by
  ext x y
  rw [mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> cases x <;> cases y <;> simp [pauli1]

lemma zPauli_mul (s s' : Bool) (z z' : Q → Bool) :
    zPauli s z * zPauli s' z' = zPauli (s ^^ s') (fun q => z q ^^ z' q) := by
  unfold zPauli signedPauli
  rw [smul_mul_smul, pauliStr_eq, pauliStr_eq, pauliStr_eq, prodMat_mul]
  simp only [pauli1_z]
  cases s <;> cases s' <;> simp

lemma zPauli_zero : zPauli false (fun _ : Q => false) = 1 := by
  unfold zPauli signedPauli
  rw [pauliStr_eq]
  have : (fun _ : Q => pauli1 (if false = true then 3 else 0)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; ext a b; cases a <;> cases b <;> simp [pauli1]
  simp only [Bool.false_eq_true, if_false, one_smul]
  rw [show (fun q : Q => pauli1 (0 : Fin 4)) = fun _ => (1 : Matrix Bool Bool ℂ) from by
    funext q; ext a b; cases a <;> cases b <;> simp [pauli1]]
  exact prodMat_one

lemma signedPauli_isSigned (s : Bool) (σ : Q → Fin 4) : IsSignedPauli (signedPauli s σ) := ⟨s, σ, rfl⟩

lemma pauliStr_00 (σ : Q → Fin 4) :
    pauliStr σ (fun _ => false) (fun _ => false) = ∏ q, pauli1 (σ q) false false := rfl

lemma pauli1_ff (i : Fin 4) : pauli1 i false false = if i = 0 ∨ i = 3 then 1 else 0 := by
  fin_cases i <;> simp [pauli1]

/-- A Pauli string with nonzero `⟨0|·|0⟩` entry is `Z`-type. -/
lemma ztype_of_00 (σ : Q → Fin 4) (h : pauliStr σ (fun _ => false) (fun _ => false) ≠ 0) :
    pauliStr σ = zPauli false (fun q => decide (σ q = 3)) ∧
      pauliStr σ (fun _ => false) (fun _ => false) = 1 := by
  have hq : ∀ q, σ q = 0 ∨ σ q = 3 := by
    intro q
    by_contra hc
    apply h
    rw [pauliStr_00]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [pauli1_ff, if_neg hc])
  constructor
  · unfold zPauli signedPauli
    simp only [Bool.false_eq_true, if_false, one_smul]
    congr 1
    funext q
    rcases hq q with h | h <;> simp [h]
  · rw [pauliStr_00]
    apply Finset.prod_eq_one
    intro q _
    rw [pauli1_ff, if_pos (hq q)]

end Pauli


section Reg

variable {kA lA kB lB : ℕ}

/-- `Reg2 ≃ (A1 ⊕ B1) ⊕ (A2 ⊕ B2)`. -/
def e2f : Reg2 kA lA kB lB → (Fin kA ⊕ Fin kB) ⊕ (Fin lA ⊕ Fin lB)
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
  | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
  | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)

def e2g : (Fin kA ⊕ Fin kB) ⊕ (Fin lA ⊕ Fin lB) → Reg2 kA lA kB lB
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
  | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)

def e2 : Reg2 kA lA kB lB ≃ (Fin kA ⊕ Fin kB) ⊕ (Fin lA ⊕ Fin lB) where
  toFun := e2f
  invFun := e2g
  left_inv q := by rcases q with (i | i) | (j | j) <;> rfl
  right_inv q := by rcases q with (i | j) | (i | j) <;> rfl

lemma part1_eq (x : Reg2 kA lA kB lB → Bool) : partA1B1 x = r1 e2 x := by
  funext q; rcases q with i | j <;> rfl

lemma part2_eq (x : Reg2 kA lA kB lB → Bool) : partA2B2 x = r2 e2 x := by
  funext q; rcases q with i | j <;> rfl

lemma tensorA1B1_eq (M1 : Matrix ((Fin kA ⊕ Fin kB) → Bool) ((Fin kA ⊕ Fin kB) → Bool) ℂ)
    (M2 : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    tensorA1B1 (kA := kA) (lA := lA) (kB := kB) (lB := lB) M1 M2 = tens e2 M1 M2 := by
  ext x y; simp only [tensorA1B1, tens, part1_eq, part2_eq]

lemma phi_glue (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) (a : (Fin kA ⊕ Fin kB) → Bool)
    (b : (Fin lA ⊕ Fin lB) → Bool) :
    phiState (kA := kA) (kB := kB) φ (glue e2 a b) = if a = (fun _ => false) then φ b else 0 := by
  simp only [phiState, part1_eq, part2_eq, r1_glue, r2_glue]

/-- `ι(w, P) = Z(w) ⊗ P` on `A1B1 | A2B2`. -/
def iota (w : (Fin kA ⊕ Fin kB) → Bool)
    (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ :=
  tens e2 (zPauli false w) P

lemma iota_mul (w w' : (Fin kA ⊕ Fin kB) → Bool)
    (P P' : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    iota w P * iota w' P' = iota (fun q => w q ^^ w' q) (P * P') := by
  unfold iota
  rw [tens_mul, zPauli_mul]
  rfl

lemma iota_one : iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) (fun _ => false) 1 = 1 := by
  unfold iota; rw [zPauli_zero, tens_one]

lemma zPauli_col0 {Q : Type} [Fintype Q] [DecidableEq Q] (w : Q → Bool) (a : Q → Bool) :
    zPauli false w a (fun _ => false) = if a = (fun _ => false) then 1 else 0 := by
  simp only [zPauli, signedPauli, Bool.false_eq_true, if_false, one_smul, pauliStr]
  by_cases h : a = fun _ => false
  · subst h; rw [if_pos rfl]
    apply Finset.prod_eq_one; intro q _
    cases w q <;> simp [pauli1]
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q = true := by
      by_contra hc; push Not at hc; apply h; funext q; simpa using hc q
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [hq]; cases w q <;> simp [pauli1])

lemma tens_mulVec_phi (A : Matrix ((Fin kA ⊕ Fin kB) → Bool) ((Fin kA ⊕ Fin kB) → Bool) ℂ)
    (B : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) (x : Reg2 kA lA kB lB → Bool) :
    (tens e2 A B *ᵥ phiState (kA := kA) (kB := kB) φ) x =
      A (r1 e2 x) (fun _ => false) * (B *ᵥ φ) (r2 e2 x) := by
  simp only [mulVec, dotProduct, tens]
  rw [sum_split e2]
  simp only [r1_glue, r2_glue, phi_glue, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; rw [if_neg ha]
  · simp

lemma iota_mulVec (w : (Fin kA ⊕ Fin kB) → Bool)
    (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) :
    iota w P *ᵥ phiState (kA := kA) (kB := kB) φ = phiState (kA := kA) (kB := kB) φ ↔
      P *ᵥ φ = φ := by
  constructor
  · intro h
    funext c
    have := congrFun h (glue e2 (fun _ => false) c)
    rw [iota, tens_mulVec_phi, r1_glue, r2_glue, zPauli_col0, phi_glue] at this
    simpa using this
  · intro h
    funext x
    rw [iota, tens_mulVec_phi, zPauli_col0, h]
    conv_rhs => rw [← glue_r e2 x, phi_glue]
    by_cases hx : r1 e2 x = fun _ => false <;> simp [hx]

end Reg


section Reg2

variable {kA lA kB lB : ℕ}

lemma signed_ne_zero {Q : Type} [Fintype Q] [DecidableEq Q] (P : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hP : IsSignedPauli P) : P ≠ 0 := by
  obtain ⟨s, σ, rfl⟩ := hP
  intro h
  have := signedPauli_sq s σ
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma signed_sq {Q : Type} [Fintype Q] [DecidableEq Q] (P : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hP : IsSignedPauli P) : P * P = 1 := by
  obtain ⟨s, σ, rfl⟩ := hP; exact signedPauli_sq s σ

lemma zdiag_ind {Q : Type} [Fintype Q] [DecidableEq Q] (w : Q → Bool) (q0 : Q) :
    zPauli false w (fun q => decide (q = q0)) (fun q => decide (q = q0)) = if w q0 then -1 else 1 := by
  simp only [zPauli, signedPauli, Bool.false_eq_true, if_false, one_smul, pauliStr]
  rw [Finset.prod_eq_single q0]
  · cases w q0 <;> simp [pauli1]
  · intro q _ hq
    simp only [hq, decide_false]
    cases w q <;> simp [pauli1]
  · simp

lemma zPauli_00 {Q : Type} [Fintype Q] [DecidableEq Q] (w : Q → Bool) :
    zPauli false w (fun _ => false) (fun _ => false) = 1 := by
  rw [zPauli_col0]; simp

lemma iota_entry (w : (Fin kA ⊕ Fin kB) → Bool)
    (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) (a a' b b') :
    iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) w P (glue e2 a b) (glue e2 a' b') =
      zPauli false w a a' * P b b' := by
  simp [iota, tens]

lemma iota_inj (w w' : (Fin kA ⊕ Fin kB) → Bool)
    (P P' : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) (hP : P ≠ 0)
    (h : iota w P = iota w' P') : w = w' ∧ P = P' := by
  have hPP : P = P' := by
    ext b b'
    have := congrFun (congrFun h (glue e2 (fun _ => false) b)) (glue e2 (fun _ => false) b')
    rwa [iota_entry, iota_entry, zPauli_00, zPauli_00, one_mul, one_mul] at this
  subst hPP
  refine ⟨?_, rfl⟩
  obtain ⟨b, b', hbb⟩ : ∃ b b', P b b' ≠ 0 := by
    by_contra hc; push Not at hc; exact hP (by ext b b'; exact hc b b')
  funext q0
  have := congrFun (congrFun h (glue e2 (fun q => decide (q = q0)) b))
    (glue e2 (fun q => decide (q = q0)) b')
  rw [iota_entry, iota_entry, zdiag_ind, zdiag_ind] at this
  have h2 := mul_right_cancel₀ hbb this
  cases hw : w q0 <;> cases hw' : w' q0 <;> simp [hw, hw'] at h2 ⊢ <;> norm_num at h2

lemma pauliStr_00_cases {Q : Type} [Fintype Q] [DecidableEq Q] (τ : Q → Fin 4) :
    pauliStr τ (fun _ => false) (fun _ => false) = 0 ∨
      pauliStr τ (fun _ => false) (fun _ => false) = 1 := by
  by_cases h : pauliStr τ (fun _ => false) (fun _ => false) = 0
  · exact Or.inl h
  · exact Or.inr (ztype_of_00 τ h).2

lemma iota_decomp (w : (Fin kA ⊕ Fin kB) → Bool)
    (P P' : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) (hP : P ≠ 0)
    (τ : (Fin kA ⊕ Fin kB) → Fin 4) (h : iota w P = tens e2 (pauliStr τ) P') :
    pauliStr τ = zPauli false w ∧ P = P' := by
  have key : ∀ b b', P b b' = pauliStr τ (fun _ => false) (fun _ => false) * P' b b' := by
    intro b b'
    have := congrFun (congrFun h (glue e2 (fun _ => false) b)) (glue e2 (fun _ => false) b')
    rw [iota_entry, zPauli_00, one_mul] at this
    rw [this]; simp [tens]
  rcases pauliStr_00_cases τ with h0 | h1
  · exfalso; apply hP; ext b b'; rw [key, h0, zero_mul]; rfl
  · have hPP : P = P' := by ext b b'; rw [key, h1, one_mul]
    subst hPP
    have hz := (ztype_of_00 τ (by rw [h1]; exact one_ne_zero)).1
    rw [hz] at h
    have := iota_inj w _ P P hP h
    rw [hz, ← this.1]
    exact ⟨rfl, rfl⟩

/-- `ι(w, P)` is a signed Pauli when `P` is. -/
lemma iota_signed (w : (Fin kA ⊕ Fin kB) → Bool) (s : Bool) (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) :
    iota w (signedPauli s σ2) =
      signedPauli s (fun q => Sum.elim (fun q1 => if w q1 then (3 : Fin 4) else 0) σ2 (e2 q)) := by
  rw [signedPauli_split e2 s]
  unfold iota zPauli signedPauli
  simp only [Bool.false_eq_true, if_false, one_smul, Equiv.apply_symm_apply, Sum.elim_inl,
    Sum.elim_inr]

lemma stab_Phi (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) (hφ : φ ≠ 0)
    (M : Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ)
    (hM : M ∈ stabGroup (phiState (kA := kA) (kB := kB) φ)) :
    ∃ w P, M = iota w P ∧ P ∈ stabGroup φ := by
  obtain ⟨⟨s, σ, rfl⟩, hfix⟩ := hM
  rw [signedPauli_split e2 s] at hfix ⊢
  set τ := fun q1 => σ (e2.symm (Sum.inl q1))
  set P2 := signedPauli s (fun q2 => σ (e2.symm (Sum.inr q2)))
  have hc : ∀ c, pauliStr τ (fun _ => false) (fun _ => false) * (P2 *ᵥ φ) c = φ c := by
    intro c
    have := congrFun hfix (glue e2 (fun _ => false) c)
    rw [tens_mulVec_phi, r1_glue, r2_glue, phi_glue, if_pos rfl] at this
    exact this
  obtain ⟨c0, hc0⟩ : ∃ c, φ c ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hφ (funext hcon)
  have hne : pauliStr τ (fun _ => false) (fun _ => false) ≠ 0 := by
    intro h0; have := hc c0; rw [h0, zero_mul] at this; exact hc0 this.symm
  obtain ⟨hz, h1⟩ := ztype_of_00 τ hne
  refine ⟨fun q => decide (τ q = 3), P2, ?_, signedPauli_isSigned _ _, ?_⟩
  · rw [hz]; rfl
  · funext c; have := hc c; rwa [h1, one_mul] at this

end Reg2


section RStruct

variable {kA lA kB lB : ℕ}

lemma tensorOp_eq {Q1 Q2 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Q2] [DecidableEq Q2]
    (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ) (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) :
    tensorOp A B = tens (Equiv.refl (Q1 ⊕ Q2)) A B := rfl

lemma tens_entry {Q1 Q2 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Q2] [DecidableEq Q2]
    (A : Matrix (Q1 → Bool) (Q1 → Bool) ℂ) (B : Matrix (Q2 → Bool) (Q2 → Bool) ℂ) (a a' b b') :
    tens (Equiv.refl (Q1 ⊕ Q2)) A B (glue (Equiv.refl _) a b) (glue (Equiv.refl _) a' b') =
      A a a' * B b b' := by
  simp [tens]

lemma tens_factor {Q1 Q2 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Q2] [DecidableEq Q2]
    (A A' : Matrix (Q1 → Bool) (Q1 → Bool) ℂ) (B B' : Matrix (Q2 → Bool) (Q2 → Bool) ℂ)
    (h : tens (Equiv.refl (Q1 ⊕ Q2)) A B = tens (Equiv.refl (Q1 ⊕ Q2)) A' B')
    (hA : A ≠ 0) (hB' : B' ≠ 0) : ∃ c : ℂ, A' = c • A ∧ B = c • B' := by
  obtain ⟨a0, a0', ha⟩ : ∃ a a', A a a' ≠ 0 := by
    by_contra hc; push Not at hc; exact hA (by ext a a'; exact hc a a')
  obtain ⟨b0, b0', hb⟩ : ∃ b b', B' b b' ≠ 0 := by
    by_contra hc; push Not at hc; exact hB' (by ext b b'; exact hc b b')
  have E : ∀ a a' b b', A a a' * B b b' = A' a a' * B' b b' := by
    intro a a' b b'
    have := congrFun (congrFun h (glue (Equiv.refl _) a b)) (glue (Equiv.refl _) a' b')
    rwa [tens_entry, tens_entry] at this
  refine ⟨A' a0 a0' / A a0 a0', ?_, ?_⟩
  · have hB : ∀ b b', B b b' = (A' a0 a0' / A a0 a0') * B' b b' := by
      intro b b'; rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, E]
    ext a a'
    have h1 := E a a' b0 b0'
    rw [hB] at h1
    simp only [Matrix.smul_apply, smul_eq_mul]
    have : A' a a' * B' b0 b0' = (A' a0 a0' / A a0 a0' * A a a') * B' b0 b0' := by
      rw [← h1]; ring
    exact mul_right_cancel₀ hb this
  · ext b b'
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, E]

lemma pauliStr_zero' {Q : Type} [Fintype Q] [DecidableEq Q] : pauliStr (fun _ : Q => (0 : Fin 4)) = 1 := by
  have := zPauli_zero (Q := Q)
  simpa [zPauli, signedPauli] using this

lemma zPauli_split {Q1 Q2 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Q2] [DecidableEq Q2]
    (s : Bool) (z : Q1 ⊕ Q2 → Bool) :
    zPauli s z = tens (Equiv.refl _) (zPauli false (fun i => z (Sum.inl i))) (zPauli s (fun j => z (Sum.inr j))) := by
  unfold zPauli
  rw [signedPauli_split (Equiv.refl _) s]
  simp [signedPauli] <;> rfl

lemma rearrange (W : Matrix (Fin kA → Bool) (Fin kA → Bool) ℂ) (X : Matrix (Fin kB → Bool) (Fin kB → Bool) ℂ)
    (Y : Matrix (Fin lA → Bool) (Fin lA → Bool) ℂ) (Z : Matrix (Fin lB → Bool) (Fin lB → Bool) ℂ) :
    tens (e2 (kA := kA) (lA := lA) (kB := kB) (lB := lB)) (tens (Equiv.refl _) W X) (tens (Equiv.refl _) Y Z) =
      tens (Equiv.refl ((Fin kA ⊕ Fin lA) ⊕ (Fin kB ⊕ Fin lB)))
        (tens (Equiv.refl _) W Y) (tens (Equiv.refl _) X Z) := by
  ext x y
  simp only [tens]
  rw [mul_mul_mul_comm]
  rfl

lemma unitary_mul_star {Q : Type} [Fintype Q] [DecidableEq Q] (U : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hU : IsClifford U) : U * Uᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff).1 hU.1
  exact this

lemma star_mul_unitary {Q : Type} [Fintype Q] [DecidableEq Q] (U : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hU : IsClifford U) : Uᴴ * U = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 hU.1
  exact this

end RStruct


section RGroup

variable {kA lA kB lB : ℕ}
variable (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
  (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)

lemma WWh (hU : IsClifford U) (hV : IsClifford V) : tensorOp U V * (tensorOp U V)ᴴ = 1 := by
  rw [tensorOp_eq, tens_conjTranspose, tens_mul, unitary_mul_star U hU, unitary_mul_star V hV, tens_one]

lemma WhW (hU : IsClifford U) (hV : IsClifford V) : (tensorOp U V)ᴴ * tensorOp U V = 1 := by
  rw [tensorOp_eq, tens_conjTranspose, tens_mul, star_mul_unitary U hU, star_mul_unitary V hV, tens_one]

lemma R_mul (hU : IsClifford U) (hV : IsClifford V)
    (M M' : Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ)
    (hM : M ∈ setR U V) (hM' : M' ∈ setR U V) : M * M' ∈ setR U V := by
  obtain ⟨s, z, rfl⟩ := hM
  obtain ⟨s', z', rfl⟩ := hM'
  refine ⟨s ^^ s', fun q => z q ^^ z' q, ?_⟩
  rw [← zPauli_mul]
  have h := WWh U V hU hV
  calc (tensorOp U V)ᴴ * zPauli s z * tensorOp U V * ((tensorOp U V)ᴴ * zPauli s' z' * tensorOp U V)
      = (tensorOp U V)ᴴ * zPauli s z * (tensorOp U V * (tensorOp U V)ᴴ) * zPauli s' z' * tensorOp U V := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma R_one (hU : IsClifford U) (hV : IsClifford V) :
    (1 : Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ) ∈ setR U V := by
  refine ⟨false, fun _ => false, ?_⟩
  rw [zPauli_zero, Matrix.mul_one, WhW U V hU hV]

lemma zPauli_sign {Q : Type} [Fintype Q] [DecidableEq Q] (s : Bool) (z : Q → Bool) :
    zPauli s z = (if s then (-1 : ℂ) else 1) • zPauli false z := by
  simp [zPauli, signedPauli]

lemma R_neg (M : Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ)
    (hM : M ∈ setR U V) : (-1 : ℂ) • M ∈ setR U V := by
  obtain ⟨s, z, rfl⟩ := hM
  refine ⟨!s, z, ?_⟩
  rw [zPauli_sign (!s), zPauli_sign s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  cases s <;> simp

lemma R_pm (M : Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ)
    (hM : M ∈ setR U V) (c : ℂ) (hc : c = 1 ∨ c = -1) : c • M ∈ setR U V := by
  rcases hc with rfl | rfl
  · simpa using hM
  · exact R_neg U V M hM

lemma R_tens (s : Bool) (z : Reg2 kA lA kB lB → Bool) :
    (tensorOp U V)ᴴ * zPauli s z * tensorOp U V =
      tens (Equiv.refl _) (Uᴴ * zPauli false (fun i => z (Sum.inl i)) * U)
        (Vᴴ * zPauli s (fun j => z (Sum.inr j)) * V) := by
  rw [tensorOp_eq, tens_conjTranspose, zPauli_split, tens_mul, tens_mul]

lemma conj_sq {Q : Type} [Fintype Q] [DecidableEq Q] (W : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hW : IsClifford W) (Z : Matrix (Q → Bool) (Q → Bool) ℂ) (hZ : Z * Z = 1) :
    (Wᴴ * Z * W) * (Wᴴ * Z * W) = 1 := by
  calc (Wᴴ * Z * W) * (Wᴴ * Z * W) = Wᴴ * Z * (W * Wᴴ) * Z * W := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [unitary_mul_star W hW, Matrix.mul_one, Matrix.mul_assoc Wᴴ Z Z, hZ, Matrix.mul_one,
        star_mul_unitary W hW]

lemma zsq {Q : Type} [Fintype Q] [DecidableEq Q] (s : Bool) (z : Q → Bool) : zPauli s z * zPauli s z = 1 :=
  signedPauli_sq s _

lemma one_ne_zero' {Q : Type} [Fintype Q] [DecidableEq Q] :
    (1 : Matrix (Q → Bool) (Q → Bool) ℂ) ≠ 0 := one_ne_zero

lemma sq_one_of_smul {Q : Type} [Fintype Q] [DecidableEq Q] (X Y : Matrix (Q → Bool) (Q → Bool) ℂ)
    (c : ℂ) (h : X = c • Y) (hX : X * X = 1) (hY : Y * Y = 1) : c = 1 ∨ c = -1 := by
  have h1 : c * c = 1 := by
    have : (c * c) • (1 : Matrix (Q → Bool) (Q → Bool) ℂ) = 1 := by
      calc (c * c) • (1 : Matrix (Q → Bool) (Q → Bool) ℂ) = (c * c) • (Y * Y) := by rw [hY]
        _ = (c • Y) * (c • Y) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = X * X := by rw [h]
        _ = 1 := hX
    have h2 := congrFun (congrFun this (fun _ => false)) (fun _ => false)
    simpa using h2
  have : (c - 1) * (c + 1) = 0 := by ring_nf; rw [sq, h1]; ring
  rcases mul_eq_zero.1 this with h3 | h3
  · left; linear_combination h3
  · right; linear_combination h3

/-- An element `X_A ⊗ X_B` of `R` with involutive factors splits: `X_A ⊗ I ∈ R` and `I ⊗ X_B ∈ R`. -/
lemma R_split (hU : IsClifford U) (hV : IsClifford V)
    (XA : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (XB : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)
    (hXA : XA * XA = 1) (hXB : XB * XB = 1) (h : tens (Equiv.refl _) XA XB ∈ setR U V) :
    tens (Equiv.refl _) XA 1 ∈ setR U V ∧ tens (Equiv.refl _) 1 XB ∈ setR U V := by
  obtain ⟨s, z, hz⟩ := h
  rw [R_tens] at hz
  set YA := Uᴴ * zPauli false (fun i => z (Sum.inl i)) * U
  set YB := Vᴴ * zPauli s (fun j => z (Sum.inr j)) * V
  have hYA : YA * YA = 1 := conj_sq U hU _ (zsq _ _)
  have hYB : YB * YB = 1 := conj_sq V hV _ (zsq _ _)
  have hXA0 : XA ≠ 0 := by intro h0; rw [h0, zero_mul] at hXA; exact one_ne_zero' hXA.symm
  have hYB0 : YB ≠ 0 := by intro h0; rw [h0, zero_mul] at hYB; exact one_ne_zero' hYB.symm
  obtain ⟨c, hc1, hc2⟩ := tens_factor XA YA XB YB hz hXA0 hYB0
  have hc : c = 1 ∨ c = -1 := sq_one_of_smul XB YB c hc2 hXB hYB
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  constructor
  · have hXA' : XA = c • YA := by rw [hc1, smul_smul, hcc, one_smul]
    rw [hXA', tens_smul_left]
    apply R_pm U V _ _ c hc
    refine ⟨false, Sum.elim (fun i => z (Sum.inl i)) (fun _ => false), ?_⟩
    rw [R_tens]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [zPauli_zero, Matrix.mul_one, star_mul_unitary V hV]
  · rw [hc2, tens_smul_right]
    apply R_pm U V _ _ c hc
    refine ⟨s, Sum.elim (fun _ => false) (fun j => z (Sum.inr j)), ?_⟩
    rw [R_tens]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [zPauli_zero, Matrix.mul_one, star_mul_unitary U hU]

end RGroup


section Key

variable {kA lA kB lB : ℕ}
variable (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
  (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)

def restrictA (w : (Fin kA ⊕ Fin kB) → Bool) : (Fin kA ⊕ Fin kB) → Bool :=
  Sum.elim (fun i => w (Sum.inl i)) (fun _ => false)
def restrictB (w : (Fin kA ⊕ Fin kB) → Bool) : (Fin kA ⊕ Fin kB) → Bool :=
  Sum.elim (fun _ => false) (fun j => w (Sum.inr j))

lemma iota_tens (w : (Fin kA ⊕ Fin kB) → Bool) (s : Bool) (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) :
    iota w (signedPauli s σ2) =
      tens (Equiv.refl ((Fin kA ⊕ Fin lA) ⊕ (Fin kB ⊕ Fin lB)))
        (tens (Equiv.refl _) (zPauli false (fun i => w (Sum.inl i))) (pauliStr (fun i => σ2 (Sum.inl i))))
        (tens (Equiv.refl _) (zPauli false (fun j => w (Sum.inr j)))
          (signedPauli s (fun j => σ2 (Sum.inr j)))) := by
  unfold iota
  rw [zPauli_split false w, signedPauli_split (Equiv.refl _) s σ2]
  exact rearrange _ _ _ _

lemma signedPauli_zero {Q : Type} [Fintype Q] [DecidableEq Q] (s : Bool) :
    signedPauli s (fun _ : Q => (0 : Fin 4)) = (if s then (-1 : ℂ) else 1) • 1 := by
  unfold signedPauli; rw [pauliStr_zero']

lemma sgn_sq (s : Bool) : (if s then (-1 : ℂ) else 1) * (if s then (-1 : ℂ) else 1) = 1 := by
  cases s <;> norm_num

lemma keyA (hU : IsClifford U) (hV : IsClifford V) (w : (Fin kA ⊕ Fin kB) → Bool) (s : Bool)
    (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) (hloc : ∀ j, σ2 (Sum.inr j) = 0)
    (hR : iota w (signedPauli s σ2) ∈ setR U V) : iota (restrictA w) (signedPauli s σ2) ∈ setR U V := by
  have h0 : (fun j => σ2 (Sum.inr j)) = fun _ => (0 : Fin 4) := funext hloc
  rw [iota_tens, h0, signedPauli_zero] at hR
  rw [iota_tens, h0, signedPauli_zero]
  simp only [restrictA, Sum.elim_inl, Sum.elim_inr]
  rw [zPauli_zero, tens_smul_right, tens_one] at *
  rw [tens_smul_right] at hR
  set XA := tens (Equiv.refl _) (zPauli false (fun i => w (Sum.inl i))) (pauliStr (fun i => σ2 (Sum.inl i)))
  set XB := tens (Equiv.refl _) (zPauli false (fun j => w (Sum.inr j))) (1 : Matrix ((Fin lB) → Bool) _ ℂ)
  have hXA : XA * XA = 1 := by
    simp only [XA]; rw [tens_mul, zsq, pauliStr_sq, tens_one]
  have hXB : XB * XB = 1 := by
    simp only [XB]; rw [tens_mul, zsq, Matrix.mul_one, tens_one]
  have hR' : tens (Equiv.refl _) XA XB ∈ setR U V := by
    have := R_pm U V _ hR (if s then (-1 : ℂ) else 1) (by cases s <;> simp)
    rwa [smul_smul, sgn_sq, one_smul] at this
  have := (R_split U V hU hV XA XB hXA hXB hR').1
  rw [tens_smul_right]
  exact R_pm U V _ this _ (by cases s <;> simp)

lemma keyB (hU : IsClifford U) (hV : IsClifford V) (w : (Fin kA ⊕ Fin kB) → Bool) (s : Bool)
    (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) (hloc : ∀ i, σ2 (Sum.inl i) = 0)
    (hR : iota w (signedPauli s σ2) ∈ setR U V) : iota (restrictB w) (signedPauli s σ2) ∈ setR U V := by
  have h0 : (fun i => σ2 (Sum.inl i)) = fun _ => (0 : Fin 4) := funext hloc
  rw [iota_tens, h0, pauliStr_zero'] at hR
  rw [iota_tens, h0, pauliStr_zero']
  simp only [restrictB, Sum.elim_inl, Sum.elim_inr]
  rw [zPauli_zero, tens_one]
  set XA := tens (Equiv.refl _) (zPauli false (fun i => w (Sum.inl i))) (1 : Matrix ((Fin lA) → Bool) _ ℂ)
  set XB := tens (Equiv.refl _) (zPauli false (fun j => w (Sum.inr j))) (signedPauli s (fun j => σ2 (Sum.inr j)))
  have hXA : XA * XA = 1 := by
    simp only [XA]; rw [tens_mul, zsq, Matrix.mul_one, tens_one]
  have hXB : XB * XB = 1 := by
    simp only [XB]; rw [tens_mul, zsq, signedPauli_sq, tens_one]
  exact (R_split U V hU hV XA XB hXA hXB hR).2

end Key


section Local

variable {kA lA kB lB : ℕ}

lemma iota_localA (w : (Fin kA ⊕ Fin kB) → Bool) (hw : ∀ j, w (Sum.inr j) = false) (s : Bool)
    (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) (hσ : ∀ j, σ2 (Sum.inr j) = 0) :
    IsLocalPauli (Set.range Sum.inl) (iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) w (signedPauli s σ2)) := by
  rw [iota_signed]
  refine ⟨s, _, rfl, ?_⟩
  intro q hq
  rcases q with q | q
  · exact absurd ⟨q, rfl⟩ hq
  · rcases q with j | j
    · show Sum.elim (fun q1 => if w q1 then (3 : Fin 4) else 0) σ2 (Sum.inl (Sum.inr j)) = 0
      simp [hw j]
    · show Sum.elim (fun q1 => if w q1 then (3 : Fin 4) else 0) σ2 (Sum.inr (Sum.inr j)) = 0
      simp [hσ j]

lemma iota_localB (w : (Fin kA ⊕ Fin kB) → Bool) (hw : ∀ i, w (Sum.inl i) = false) (s : Bool)
    (σ2 : (Fin lA ⊕ Fin lB) → Fin 4) (hσ : ∀ i, σ2 (Sum.inl i) = 0) :
    IsLocalPauli (Set.range Sum.inr) (iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) w (signedPauli s σ2)) := by
  rw [iota_signed]
  refine ⟨s, _, rfl, ?_⟩
  intro q hq
  rcases q with q | q
  · rcases q with i | i
    · show Sum.elim (fun q1 => if w q1 then (3 : Fin 4) else 0) σ2 (Sum.inl (Sum.inl i)) = 0
      simp [hw i]
    · show Sum.elim (fun q1 => if w q1 then (3 : Fin 4) else 0) σ2 (Sum.inr (Sum.inl i)) = 0
      simp [hσ i]
  · exact absurd ⟨q, rfl⟩ hq

lemma local_of_iota_A (w : (Fin kA ⊕ Fin kB) → Bool)
    (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) (hP : P ≠ 0)
    (h : IsLocalPauli (Set.range Sum.inl) (iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) w P)) :
    ∃ s σ2, P = signedPauli s σ2 ∧ ∀ j, σ2 (Sum.inr j) = 0 := by
  obtain ⟨s, σ, hM, hσ⟩ := h
  rw [signedPauli_split e2] at hM
  obtain ⟨_, hPP⟩ := iota_decomp w P _ hP _ hM
  refine ⟨s, _, hPP, ?_⟩
  intro j
  exact hσ (Sum.inr (Sum.inr j)) (by rintro ⟨q, hq⟩; cases hq)

lemma local_of_iota_B (w : (Fin kA ⊕ Fin kB) → Bool)
    (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) (hP : P ≠ 0)
    (h : IsLocalPauli (Set.range Sum.inr) (iota (kA := kA) (lA := lA) (kB := kB) (lB := lB) w P)) :
    ∃ s σ2, P = signedPauli s σ2 ∧ ∀ i, σ2 (Sum.inl i) = 0 := by
  obtain ⟨s, σ, hM, hσ⟩ := h
  rw [signedPauli_split e2] at hM
  obtain ⟨_, hPP⟩ := iota_decomp w P _ hP _ hM
  refine ⟨s, _, hPP, ?_⟩
  intro i
  exact hσ (Sum.inl (Sum.inr i)) (by rintro ⟨q, hq⟩; cases hq)

lemma localA2_iff (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    IsLocalPauli (Set.range Sum.inl) P ↔ ∃ s σ2, P = signedPauli s σ2 ∧ ∀ j, σ2 (Sum.inr j) = 0 := by
  constructor
  · rintro ⟨s, σ, rfl, hσ⟩
    exact ⟨s, σ, rfl, fun j => hσ _ (by rintro ⟨q, hq⟩; cases hq)⟩
  · rintro ⟨s, σ, rfl, hσ⟩
    refine ⟨s, σ, rfl, ?_⟩
    intro q hq
    rcases q with i | j
    · exact absurd ⟨i, rfl⟩ hq
    · exact hσ j

lemma localB2_iff (P : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    IsLocalPauli (Set.range Sum.inr) P ↔ ∃ s σ2, P = signedPauli s σ2 ∧ ∀ i, σ2 (Sum.inl i) = 0 := by
  constructor
  · rintro ⟨s, σ, rfl, hσ⟩
    exact ⟨s, σ, rfl, fun i => hσ _ (by rintro ⟨q, hq⟩; cases hq)⟩
  · rintro ⟨s, σ, rfl, hσ⟩
    refine ⟨s, σ, rfl, ?_⟩
    intro q hq
    rcases q with i | j
    · exact hσ i
    · exact absurd ⟨j, rfl⟩ hq

lemma prod_local (s s' : Bool) (σA σB : (Fin lA ⊕ Fin lB) → Fin 4)
    (hA : ∀ j, σA (Sum.inr j) = 0) (hB : ∀ i, σB (Sum.inl i) = 0) :
    signedPauli s σA * signedPauli s' σB =
      signedPauli (s ^^ s') (Sum.elim (fun i => σA (Sum.inl i)) (fun j => σB (Sum.inr j))) ∧
    signedPauli s σA * signedPauli s' σB = signedPauli s' σB * signedPauli s σA := by
  have h1 : (fun j => σA (Sum.inr j)) = fun _ => (0 : Fin 4) := funext hA
  have h2 : (fun i => σB (Sum.inl i)) = fun _ => (0 : Fin 4) := funext hB
  rw [signedPauli_split (Equiv.refl _) s σA, signedPauli_split (Equiv.refl _) s' σB,
    signedPauli_split (Equiv.refl _) (s ^^ s')]
  simp only [Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr]
  rw [h1, h2, signedPauli_zero, pauliStr_zero']
  constructor
  · rw [tens_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    congr 1
    unfold signedPauli
    rw [smul_smul]
    cases s <;> cases s' <;> simp
  · rw [tens_mul, tens_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]

end Local


section Count

variable {kA lA kB lB : ℕ}
variable (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
  (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)

abbrev Mat2 (lA lB : ℕ) := Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ

def Kset : Set ((Fin kA ⊕ Fin kB) → Bool) := {k | iota (lA := lA) (lB := lB) k 1 ∈ setR U V}

def lift (P : Mat2 lA lB) : (Fin kA ⊕ Fin kB) → Bool := by
  classical
  exact if h : ∃ w, iota (kA := kA) (kB := kB) w P ∈ setR U V then Classical.choose h else fun _ => false

lemma lift_spec (P : Mat2 lA lB) (h : ∃ w, iota (kA := kA) (kB := kB) w P ∈ setR U V) :
    iota (lift U V P) P ∈ setR U V := by
  unfold lift; rw [dif_pos h]; exact Classical.choose_spec h

def fmap (kp : ((Fin kA ⊕ Fin kB) → Bool) × Mat2 lA lB) :
    Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ :=
  iota (fun q => lift U V kp.2 q ^^ kp.1 q) kp.2

lemma fmap_injOn (S : Set (((Fin kA ⊕ Fin kB) → Bool) × Mat2 lA lB)) (hS : ∀ kp ∈ S, kp.2 ≠ 0) :
    Set.InjOn (fmap U V) S := by
  rintro ⟨k, P⟩ h ⟨k', P'⟩ h' heq
  obtain ⟨h1, h2⟩ := iota_inj _ _ P P' (hS _ h) heq
  subst h2
  simp only [Prod.mk.injEq, and_true]
  funext q
  have := congrFun h1 q
  simp only at this
  cases hk : k q <;> cases hk' : k' q <;> simp_all

lemma iota_eq (w : (Fin kA ⊕ Fin kB) → Bool) (P : Mat2 lA lB) :
    tensorA1B1 (zPauli false w) P = iota w P := tensorA1B1_eq _ _

lemma xor_cancel (a b : Bool) : (a ^^ (b ^^ a)) = b := by cases a <;> cases b <;> rfl

lemma one_signed : (1 : Mat2 lA lB) = signedPauli false (fun _ => 0) := by
  rw [signedPauli_zero]; simp

variable (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ)

/-- `G_Φ = f(K × G_φ)`. -/
lemma G_eq (hU : IsClifford U) (hV : IsClifford V) (hφ : φ ≠ 0) :
    stabGroup (phiState (kA := kA) (kB := kB) φ) ∩ setR U V =
      fmap U V '' (Kset (lA := lA) (lB := lB) U V ×ˢ (stabGroup φ ∩ setT U V)) := by
  ext M
  constructor
  · rintro ⟨hMs, hMR⟩
    obtain ⟨w, P, rfl, hPs⟩ := stab_Phi φ hφ M hMs
    have hT : ∃ w, iota (kA := kA) (kB := kB) w P ∈ setR U V := ⟨w, hMR⟩
    have hl := lift_spec U V P hT
    refine ⟨(fun q => w q ^^ lift U V P q, P), ⟨?_, hPs, hPs.1, w, by rw [iota_eq]; exact hMR⟩, ?_⟩
    · show iota _ 1 ∈ setR U V
      have := R_mul U V hU hV _ _ hMR hl
      rwa [iota_mul, signed_sq P hPs.1] at this
    · simp only [fmap]
      congr 1
      funext q; exact xor_cancel _ _
  · rintro ⟨⟨k, P⟩, ⟨hk, hPs, hPT⟩, rfl⟩
    dsimp only at hk hPs hPT
    obtain ⟨_, w, hw⟩ := hPT
    rw [iota_eq] at hw
    have hl := lift_spec U V P ⟨w, hw⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨s, σ, hP⟩ := hPs.1
      simp only [fmap]; rw [hP, iota_signed]; exact signedPauli_isSigned _ _
    · simp only [fmap]; exact (iota_mulVec _ _ φ).2 hPs.2
    · have := R_mul U V hU hV _ _ hl hk
      simp only [fmap]
      rwa [iota_mul, Matrix.mul_one] at this


lemma prodAB (PA PB : Mat2 lA lB) (hA : IsLocalPauli (Set.range Sum.inl) PA)
    (hB : IsLocalPauli (Set.range Sum.inr) PB) :
    IsSignedPauli (PA * PB) ∧ (PA * PB) * (PA * PB) = 1 := by
  obtain ⟨sA, σA, rfl, hσA⟩ := (localA2_iff PA).1 hA
  obtain ⟨sB, σB, rfl, hσB⟩ := (localB2_iff PB).1 hB
  obtain ⟨h1, _⟩ := prod_local sA sB σA σB hσA hσB
  rw [h1]
  exact ⟨signedPauli_isSigned _ _, signedPauli_sq _ _⟩

lemma N_eq (hU : IsClifford U) (hV : IsClifford V) (hφ : φ ≠ 0) :
    setMul {M ∈ stabGroup (phiState (kA := kA) (kB := kB) φ) ∩ setR U V | IsLocalPauli (Set.range Sum.inl) M}
      {M ∈ stabGroup (phiState (kA := kA) (kB := kB) φ) ∩ setR U V | IsLocalPauli (Set.range Sum.inr) M} =
    fmap U V '' (Kset (lA := lA) (lB := lB) U V ×ˢ
      setMul {P ∈ stabGroup φ ∩ setT U V | IsLocalPauli (Set.range Sum.inl) P}
        {P ∈ stabGroup φ ∩ setT U V | IsLocalPauli (Set.range Sum.inr) P}) := by
  ext M
  constructor
  · rintro ⟨MA, ⟨⟨hAs, hAR⟩, hAloc⟩, MB, ⟨⟨hBs, hBR⟩, hBloc⟩, rfl⟩
    obtain ⟨wa, PA, rfl, hPAs⟩ := stab_Phi φ hφ MA hAs
    obtain ⟨wb, PB, rfl, hPBs⟩ := stab_Phi φ hφ MB hBs
    obtain ⟨sA, σA, hPA, hσA⟩ := local_of_iota_A wa PA (signed_ne_zero PA hPAs.1) hAloc
    obtain ⟨sB, σB, hPB, hσB⟩ := local_of_iota_B wb PB (signed_ne_zero PB hPBs.1) hBloc
    have hLA : IsLocalPauli (Set.range Sum.inl) PA := (localA2_iff PA).2 ⟨sA, σA, hPA, hσA⟩
    have hLB : IsLocalPauli (Set.range Sum.inr) PB := (localB2_iff PB).2 ⟨sB, σB, hPB, hσB⟩
    obtain ⟨hPsig, hPP⟩ := prodAB PA PB hLA hLB
    have hMR : iota wa PA * iota wb PB ∈ setR U V := R_mul U V hU hV _ _ hAR hBR
    show iota wa PA * iota wb PB ∈ _
    rw [iota_mul] at hMR ⊢
    have hl := lift_spec U V (PA * PB) ⟨_, hMR⟩
    refine ⟨(fun q => (wa q ^^ wb q) ^^ lift U V (PA * PB) q, PA * PB), ⟨?_, ?_⟩, ?_⟩
    · show iota _ 1 ∈ setR U V
      have := R_mul U V hU hV _ _ hMR hl
      rwa [iota_mul, hPP] at this
    · exact ⟨PA, ⟨⟨hPAs, hPAs.1, wa, by rw [iota_eq]; exact hAR⟩, hLA⟩,
        PB, ⟨⟨hPBs, hPBs.1, wb, by rw [iota_eq]; exact hBR⟩, hLB⟩, rfl⟩
    · simp only [fmap]
      congr 1
      funext q; exact xor_cancel _ _
  · rintro ⟨⟨k, P⟩, ⟨hk, PA, ⟨⟨hPAs, hPAT⟩, hLA⟩, PB, ⟨⟨hPBs, hPBT⟩, hLB⟩, hPAB⟩, rfl⟩
    dsimp only at hk hPAB
    subst hPAB
    obtain ⟨sA, σA, hPA, hσA⟩ := (localA2_iff PA).1 hLA
    obtain ⟨sB, σB, hPB, hσB⟩ := (localB2_iff PB).1 hLB
    obtain ⟨_, wa, hwa⟩ := hPAT
    obtain ⟨_, wb, hwb⟩ := hPBT
    rw [iota_eq] at hwa hwb
    rw [hPA] at hwa
    rw [hPB] at hwb
    have hA' := keyA U V hU hV wa sA σA hσA hwa
    have hB' := keyB U V hU hV wb sB σB hσB hwb
    rw [← hPA] at hA'
    rw [← hPB] at hB'
    obtain ⟨hPsig, hPP⟩ := prodAB PA PB hLA hLB
    have hT : iota (fun q => restrictA wa q ^^ restrictB wb q) (PA * PB) ∈ setR U V := by
      have := R_mul U V hU hV _ _ hA' hB'
      rwa [iota_mul] at this
    have hl := lift_spec U V (PA * PB) ⟨_, hT⟩
    have hf : iota (fun q => lift U V (PA * PB) q ^^ k q) (PA * PB) ∈ setR U V := by
      have := R_mul U V hU hV _ _ hl hk
      rwa [iota_mul, Matrix.mul_one] at this
    set L := fun q => lift U V (PA * PB) q ^^ k q with hL
    set d := fun q => L q ^^ (restrictA wa q ^^ restrictB wb q) with hd
    have hdR : iota d 1 ∈ setR U V := by
      have := R_mul U V hU hV _ _ hf hT
      rwa [iota_mul, hPP] at this
    rw [one_signed] at hdR
    have hdA := keyA U V hU hV d false _ (fun _ => rfl) hdR
    have hdB := keyB U V hU hV d false _ (fun _ => rfl) hdR
    rw [← one_signed] at hdA hdB
    refine ⟨iota (fun q => restrictA wa q ^^ restrictA d q) PA, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
      iota (fun q => restrictB wb q ^^ restrictB d q) PB, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hPA, iota_signed]; exact signedPauli_isSigned _ _
    · exact (iota_mulVec _ _ φ).2 hPAs.2
    · have := R_mul U V hU hV _ _ hA' hdA
      rwa [iota_mul, Matrix.mul_one] at this
    · rw [hPA]
      exact iota_localA _ (fun j => by simp [restrictA]) sA σA hσA
    · rw [hPB, iota_signed]; exact signedPauli_isSigned _ _
    · exact (iota_mulVec _ _ φ).2 hPBs.2
    · have := R_mul U V hU hV _ _ hB' hdB
      rwa [iota_mul, Matrix.mul_one] at this
    · rw [hPB]
      exact iota_localB _ (fun i => by simp [restrictB]) sB σB hσB
    · show iota _ PA * iota _ PB = _
      rw [iota_mul]
      simp only [fmap]
      congr 1
      funext q
      rcases q with i | j
      · simp only [restrictA, restrictB, hd, hL, Sum.elim_inl]
        cases wa (Sum.inl i) <;> cases lift U V (PA * PB) (Sum.inl i) <;> cases k (Sum.inl i) <;> rfl
      · simp only [restrictA, restrictB, hd, hL, Sum.elim_inr]
        cases wb (Sum.inr j) <;> cases lift U V (PA * PB) (Sum.inr j) <;> cases k (Sum.inr j) <;> rfl

end Count

end W3C

open W3C in
theorem solution (kA lA kB lB : ℕ)
    (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)
    (hU : IsClifford U) (hV : IsClifford V)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) (hφ : IsStabState φ) :
    orderHPhi U V φ = orderHphi U V φ := by
  have hφ0 : φ ≠ 0 := by
    intro h
    have := hφ.1
    rw [h] at this
    simp [normSq] at this
  simp only [orderHPhi, orderHphi, quotOrder]
  rw [N_eq U V φ hU hV hφ0, G_eq U V φ hU hV hφ0]
  have hinj1 := fmap_injOn U V (Kset (lA := lA) (lB := lB) U V ×ˢ (stabGroup φ ∩ setT U V))
    (fun kp hkp => signed_ne_zero _ hkp.2.1.1)
  have hinj2 := fmap_injOn U V (Kset (lA := lA) (lB := lB) U V ×ˢ
      setMul {P ∈ stabGroup φ ∩ setT U V | IsLocalPauli (Set.range Sum.inl) P}
        {P ∈ stabGroup φ ∩ setT U V | IsLocalPauli (Set.range Sum.inr) P})
    (fun kp hkp => by
      obtain ⟨_, PA, ⟨_, hLA⟩, PB, ⟨_, hLB⟩, hP⟩ := hkp
      rw [← hP]
      exact signed_ne_zero _ (prodAB PA PB hLA hLB).1)
  rw [hinj1.ncard_image, hinj2.ncard_image, Set.ncard_prod, Set.ncard_prod]
  have hK : (Kset (kA := kA) (lA := lA) (kB := kB) (lB := lB) U V).ncard ≠ 0 := by
    have hmem : (fun _ => false) ∈ Kset (kA := kA) (lA := lA) (kB := kB) (lB := lB) U V := by
      show iota _ 1 ∈ setR U V
      rw [iota_one]; exact R_one U V hU hV
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hmem⟩ |>.ne'
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hK)]
