-- Prove2me | solution 1 for OneGateComplexity.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:50:39.514765+00:00
-- url     : https://prove2.me/submissions/f7829125-914e-45d5-86ad-740c3e5f1dad

import Mathlib
import Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity
namespace L1

lemma pauli1_herm (a : Fin 4) (i j : Fin 2) : star (pauli1 a j i) = pauli1 a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli1]

lemma pauli1_sq (a : Fin 4) (i j : Fin 2) :
    ∑ b : Fin 2, pauli1 a i b * pauli1 a b j = if i = j then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli1, Fin.sum_univ_two]

lemma pauli1_trace (a : Fin 4) :
    ∑ b : Fin 2, pauli1 a b b = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli1, Fin.sum_univ_two] <;> norm_num

lemma pauli1_complete (i j k l : Fin 2) :
    ∑ a : Fin 4, pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauli1, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

lemma prod_sum_swap {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (F : Fin n → κ → ℂ) :
    ∑ y : Fin n → κ, ∏ k, F k (y k) = ∏ k, ∑ b, F k b := by
  rw [Finset.prod_univ_sum]
  simp

lemma pauliMat_mul_apply {n : ℕ} (p q : PauliStr n) (x z : Idx n) :
    (pauliMat p * pauliMat q) x z = ∏ k, ∑ b : Fin 2, pauli1 (p k) (x k) b * pauli1 (q k) b (z k) := by
  rw [Matrix.mul_apply]
  simp only [pauliMat]
  rw [← prod_sum_swap]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

lemma pauliMat_sq {n : ℕ} (p : PauliStr n) : pauliMat p * pauliMat p = 1 := by
  ext x z
  rw [pauliMat_mul_apply]
  simp_rw [pauli1_sq]
  rw [Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ z k := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg hk])

lemma pauliMat_herm {n : ℕ} (p : PauliStr n) : (pauliMat p)ᴴ = pauliMat p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliMat]
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact pauli1_herm _ _ _

lemma pauliMat_trace {n : ℕ} (p : PauliStr n) (hp : p ≠ 0) : (pauliMat p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliMat]
  rw [prod_sum_swap (fun k b => pauli1 (p k) b b)]
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra hc; push_neg at hc; exact hp (funext hc)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [pauli1_trace, if_neg hk])

lemma pauliMat_complete {n : ℕ} (x y z w : Idx n) :
    ∑ p : PauliStr n, pauliMat p x y * pauliMat p z w =
      if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
  simp only [pauliMat]
  have : ∀ p : PauliStr n, (∏ k, pauli1 (p k) (x k) (y k)) * ∏ k, pauli1 (p k) (z k) (w k) =
      ∏ k, (pauli1 (p k) (x k) (y k) * pauli1 (p k) (z k) (w k)) := by
    intro p; rw [Finset.prod_mul_distrib]
  simp_rw [this]
  rw [prod_sum_swap (fun k a => pauli1 a (x k) (y k) * pauli1 a (z k) (w k))]
  simp_rw [pauli1_complete]
  by_cases h : x = w ∧ y = z
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, ¬ (x k = w k ∧ y k = z k) := by
      by_contra hc; push_neg at hc
      exact h ⟨funext (fun k => (hc k).1), funext (fun k => (hc k).2)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg hk])


lemma trace_mul_eq {n : ℕ} (A X : Mat n) :
    (A * X).trace = ∑ x, ∑ y, A x y * X y x := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma tau_complete {n : ℕ} (X Y : Mat n) :
    ∑ p : PauliStr n, tau (pauliMat p * X) * tau (pauliMat p * Y) = tau (X * Y) := by
  simp only [tau, trace_mul_eq]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : ∀ x y z w : Idx n, ∑ p : PauliStr n, (pauliMat p x y * X y x) * (pauliMat p z w * Y w z)
      = if x = w ∧ y = z then (2 : ℂ) ^ n * (X y x * Y w z) else 0 := by
    intro x y z w
    have : ∀ p : PauliStr n, (pauliMat p x y * X y x) * (pauliMat p z w * Y w z) =
        (pauliMat p x y * pauliMat p z w) * (X y x * Y w z) := by intro p; ring
    simp_rw [this]
    rw [← Finset.sum_mul, pauliMat_complete]
    by_cases h : x = w ∧ y = z <;> simp [h]
  calc ∑ p : PauliStr n, ((2 : ℂ) ^ n)⁻¹ * (∑ x, ∑ y, pauliMat p x y * X y x) *
        (((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, pauliMat p x y * Y y x)
      = ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, ∑ z, ∑ w,
          ∑ p : PauliStr n, (pauliMat p x y * X y x) * (pauliMat p z w * Y w z) := by
        have hp : ∀ p : PauliStr n, ((2 : ℂ) ^ n)⁻¹ * (∑ x, ∑ y, pauliMat p x y * X y x) *
            (((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, pauliMat p x y * Y y x) =
            ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, ∑ z, ∑ w,
              (pauliMat p x y * X y x) * (pauliMat p z w * Y w z) := by
          intro p
          rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring]
          congr 1
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro x _
          simp_rw [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
        simp_rw [hp]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.sum_comm]
    _ = ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, (2 : ℂ) ^ n * (X y x * Y x y) := by
        congr 1
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp_rw [key]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ x) h
        · intro z _ hz
          apply Finset.sum_eq_zero
          intro w _
          simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ y) h
    _ = ((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, X x y * Y y x := by
        have e1 : ∑ x : Idx n, ∑ y : Idx n, (2 : ℂ) ^ n * (X y x * Y x y) =
            (2 : ℂ) ^ n * ∑ x, ∑ y, X x y * Y y x := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [e1]
        field_simp

lemma tau_one (n : ℕ) : tau (1 : Mat n) = 1 := by
  simp [tau, Matrix.trace_one]

lemma tau_mul_comm {n : ℕ} (A B : Mat n) : tau (A * B) = tau (B * A) := by
  unfold tau; rw [Matrix.trace_mul_comm]

lemma tau_star {n : ℕ} (A : Mat n) : tau Aᴴ = star (tau A) := by
  simp [tau, Matrix.trace_conjTranspose]

lemma tau_add {n : ℕ} (A B : Mat n) : tau (A + B) = tau A + tau B := by
  simp [tau, Matrix.trace_add, mul_add]

lemma tau_smul {n : ℕ} (c : ℂ) (A : Mat n) : tau (c • A) = c * tau A := by
  simp [tau, Matrix.trace_smul]; ring


/-- `(c + i s Q)` with `Q` Hermitian involution. -/
lemma cs_mul {n : ℕ} (Q : Mat n) (hQ : Q * Q = 1) (a b c d : ℂ) :
    (a • (1 : Mat n) + b • Q) * (c • 1 + d • Q) = (a * c + b * d) • 1 + (a * d + b * c) • Q := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hQ]
  rw [add_smul, add_smul, mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

lemma rot_eq {n : ℕ} (P : PauliStr n) (θ : Angle) :
    rot P θ = ((Real.Angle.cos θ : ℝ) : ℂ) • (1 : Mat n) +
      (Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) • pauliMat P := rfl

lemma rot_conj {n : ℕ} (P : PauliStr n) (θ : Angle) :
    (rot P θ)ᴴ = ((Real.Angle.cos θ : ℝ) : ℂ) • (1 : Mat n) +
      (-(Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ))) • pauliMat P := by
  rw [rot_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pauliMat_herm]
  congr 2
  · simp
  · simp [Complex.conj_ofReal]

lemma rot_unitary {n : ℕ} (P : PauliStr n) (θ : Angle) : rot P θ ∈ unitaryGroup (Idx n) ℂ := by
  have hcs := Real.Angle.cos_sq_add_sin_sq θ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rot_conj, rot_eq,
    cs_mul _ (pauliMat_sq P)]
  have h1 : ((Real.Angle.cos θ : ℝ) : ℂ) * ((Real.Angle.cos θ : ℝ) : ℂ) +
      -(Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) = 1 := by
    have : ((Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2 : ℝ) : ℂ) = 1 := by rw [hcs]; simp
    push_cast at this
    rw [← this]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : ((Real.Angle.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) +
      -(Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) * ((Real.Angle.cos θ : ℝ) : ℂ) = 0 := by ring
  rw [h1, h2, zero_smul, add_zero, one_smul]

lemma rot_add {n : ℕ} (P : PauliStr n) (θ : Angle) (h : ℝ) :
    rot P (θ + (h : Angle)) = rot P θ * (((Real.cos h : ℝ) : ℂ) • (1 : Mat n) +
      (Complex.I * ((Real.sin h : ℝ) : ℂ)) • pauliMat P) := by
  have e1 : Real.Angle.cos (θ + (h : Angle)) =
      Real.Angle.cos θ * Real.cos h - Real.Angle.sin θ * Real.sin h := by
    have := Real.Angle.cos_add θ (h : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    exact this
  have e2 : Real.Angle.sin (θ + (h : Angle)) =
      Real.Angle.sin θ * Real.cos h + Real.Angle.cos θ * Real.sin h := by
    have := Real.Angle.sin_add θ (h : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    exact this
  rw [rot_eq, rot_eq, cs_mul _ (pauliMat_sq P), e1, e2]
  congr 2
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · push_cast; ring

lemma rotStep_mem {n : ℕ} (s : NIPauli n × Angle) : rotStep s ∈ unitaryGroup (Idx n) ℂ :=
  rot_unitary _ _

lemma prefixProd_rot_mem {n T : ℕ} (ω : Fin T → NIPauli n × Angle) :
    ∀ m : ℕ, prefixProd rotStep ω m ∈ unitaryGroup (Idx n) ℂ
  | 0 => by simp [prefixProd]
  | m + 1 => by
    simp only [prefixProd]
    refine mul_mem ?_ (prefixProd_rot_mem ω m)
    split_ifs
    · exact rotStep_mem _
    · exact one_mem _


lemma step_eq_of_ne {n T : ℕ} (P : Fin T → NIPauli n) (θ : Fin T → Angle) (j : Fin T) (t : Angle)
    (m : ℕ) (hm : m ≠ j.val) :
    (if h : m < T then rotStep (withAngles P (Function.update θ j t) ⟨m, h⟩) else 1) =
      (if h : m < T then rotStep (withAngles P θ ⟨m, h⟩) else 1) := by
  split_ifs with h
  · have hne : (⟨m, h⟩ : Fin T) ≠ j := fun e => hm (by rw [← e])
    simp [withAngles, Function.update_of_ne hne]
  · rfl

lemma shift {n T : ℕ} (P : Fin T → NIPauli n) (θ : Fin T → Angle) (j : Fin T) (h : ℝ) :
    ∀ m : ℕ, prefixProd rotStep (withAngles P (Function.update θ j (θ j + (h : Angle)))) m =
      if m ≤ j.val then prefixProd rotStep (withAngles P θ) m
      else ((Real.cos h : ℝ) : ℂ) • prefixProd rotStep (withAngles P θ) m +
        (Complex.I * ((Real.sin h : ℝ) : ℂ)) •
          (prefixProd rotStep (withAngles P θ) m * Xrot (withAngles P θ) j) := by
  intro m
  induction m with
  | zero => simp [prefixProd]
  | succ m ih =>
    simp only [prefixProd]
    by_cases hmj : m + 1 ≤ j.val
    · rw [if_pos hmj, step_eq_of_ne P θ j _ m (by omega), ih, if_pos (by omega)]
    · rw [if_neg hmj]
      by_cases hm : m = j.val
      · -- the step at `j`
        have hjT : m < T := hm ▸ j.2
        rw [ih, if_pos (by omega), dif_pos hjT, dif_pos hjT]
        have hjm : (⟨m, hjT⟩ : Fin T) = j := Fin.ext hm
        rw [hjm]
        simp only [withAngles, Function.update_self, rotStep]
        rw [rot_add]
        set B := prefixProd rotStep (withAngles P θ) m with hB
        have hBu : B * Bᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_rot_mem _ m)
        have hX : Xrot (withAngles P θ) j = Bᴴ * pauliMat (P j).1 * B := by
          simp only [Xrot, withAngles, hB, hm]
        rw [hX]
        have e : B * (Bᴴ * pauliMat (P j).1 * B) = pauliMat (P j).1 * B := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBu, Matrix.one_mul]
        rw [Matrix.mul_assoc (rot (P j).1 (θ j)) B, e]
        simp only [Matrix.mul_assoc, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
          Matrix.mul_smul]
      · rw [step_eq_of_ne P θ j _ m hm, ih, if_neg (by omega)]
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]


lemma Xrot_eq {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) :
    Xrot ω j = (prefixProd rotStep ω j)ᴴ * pauliMat (ω j).1.1 * prefixProd rotStep ω j := rfl

lemma Xrot_sq {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) :
    Xrot ω j * Xrot ω j = 1 := by
  rw [Xrot_eq]
  set B := prefixProd rotStep ω j
  have hBu : B * Bᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_rot_mem _ _)
  have hBu' : Bᴴ * B = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (prefixProd_rot_mem _ _)
  calc Bᴴ * pauliMat (ω j).1.1 * B * (Bᴴ * pauliMat (ω j).1.1 * B)
      = Bᴴ * pauliMat (ω j).1.1 * (B * Bᴴ) * pauliMat (ω j).1.1 * B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hBu, Matrix.mul_one, Matrix.mul_assoc (Bᴴ), pauliMat_sq, Matrix.mul_one, hBu']

lemma Xrot_herm {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) :
    (Xrot ω j)ᴴ = Xrot ω j := by
  rw [Xrot_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    pauliMat_herm, Matrix.mul_assoc]

lemma tau_Xrot {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) : tau (Xrot ω j) = 0 := by
  rw [Xrot_eq]
  set B := prefixProd rotStep ω j
  have hBu : B * Bᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_rot_mem _ _)
  rw [tau_mul_comm, ← Matrix.mul_assoc, hBu, Matrix.one_mul]
  simp [tau, pauliMat_trace _ (ω j).1.2]

lemma Xrot_update {n T : ℕ} (P : Fin T → NIPauli n) (θ : Fin T → Angle) (j : Fin T) (h : ℝ) :
    Xrot (withAngles P (Function.update θ j (θ j + (h : Angle)))) j = Xrot (withAngles P θ) j := by
  rw [Xrot_eq, Xrot_eq, shift P θ j h j.val, if_pos le_rfl]
  simp [withAngles]

/-- `f(θ) = Re τ(V† U(θ))`. -/
noncomputable def fF {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (θ : Fin T → Angle) : ℝ :=
  (tau (Vᴴ * rotU (withAngles P θ))).re

/-- `W_j(θ) = Re τ(V† · i U(θ) X_j(θ))`. -/
noncomputable def WF {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (j : Fin T)
    (θ : Fin T → Angle) : ℝ :=
  (tau (Vᴴ * (Complex.I • (rotU (withAngles P θ) * Xrot (withAngles P θ) j)))).re

lemma rotU_update {n T : ℕ} (P : Fin T → NIPauli n) (θ : Fin T → Angle) (j : Fin T) (h : ℝ) :
    rotU (withAngles P (Function.update θ j (θ j + (h : Angle)))) =
      ((Real.cos h : ℝ) : ℂ) • rotU (withAngles P θ) +
        (Complex.I * ((Real.sin h : ℝ) : ℂ)) • (rotU (withAngles P θ) * Xrot (withAngles P θ) j) := by
  unfold rotU
  rw [shift P θ j h T, if_neg (by have := j.2; omega)]

lemma fF_update {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (θ : Fin T → Angle) (j : Fin T)
    (h : ℝ) :
    fF P V (Function.update θ j (θ j + (h : Angle))) =
      Real.cos h * fF P V θ + Real.sin h * WF P V j θ := by
  unfold fF WF
  rw [rotU_update]
  set c := Real.cos h
  set s := Real.sin h
  set U := rotU (withAngles P θ)
  set X := Xrot (withAngles P θ) j
  simp only [Matrix.mul_add, Matrix.mul_smul, tau_add, tau_smul]
  set a := tau (Vᴴ * U)
  set b := tau (Vᴴ * (U * X))
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

lemma WF_update {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (θ : Fin T → Angle) (j : Fin T)
    (h : ℝ) :
    WF P V j (Function.update θ j (θ j + (h : Angle))) =
      Real.cos h * WF P V j θ - Real.sin h * fF P V θ := by
  unfold fF WF
  rw [Xrot_update, rotU_update]
  set c := Real.cos h
  set s := Real.sin h
  set U := rotU (withAngles P θ)
  set X := Xrot (withAngles P θ) j
  have hXX : X * X = 1 := Xrot_sq _ _
  have e : ((c : ℂ) • U + (Complex.I * (s : ℂ)) • (U * X)) * X =
      (c : ℂ) • (U * X) + (Complex.I * (s : ℂ)) • U := by
    rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hXX, Matrix.mul_one]
  rw [e]
  simp only [smul_add, Matrix.mul_add, Matrix.mul_smul, tau_add, tau_smul]
  set a := tau (Vᴴ * U)
  set b := tau (Vᴴ * (U * X))
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring


lemma tau_herm_mul_im {n : ℕ} {A B : Mat n} (hA : Aᴴ = A) (hB : Bᴴ = B) : (tau (A * B)).im = 0 := by
  have h1 : tau ((A * B)ᴴ) = tau (A * B) := by
    rw [Matrix.conjTranspose_mul, hA, hB, tau_mul_comm]
  rw [tau_star] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith

lemma re_tau_herm {n : ℕ} {X : Mat n} (hX : Xᴴ = X) (M : Mat n) :
    (tau (X * M)).re = (tau (X * ((1 / 2 : ℂ) • (M + Mᴴ)))).re := by
  have h1 : (tau (X * Mᴴ)).re = (tau (X * M)).re := by
    have : tau (X * Mᴴ) = star (tau (X * M)) := by
      rw [← tau_star, Matrix.conjTranspose_mul, hX, tau_mul_comm]
    rw [this]; simp
  rw [Matrix.mul_smul, Matrix.mul_add, tau_smul, tau_add]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im]
  norm_num
  rw [h1]; ring

lemma sum_pauli_split {n : ℕ} (F : PauliStr n → ℝ) :
    ∑ p : PauliStr n, F p = F 0 + ∑ q : NIPauli n, F q.1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase 0) (p := fun p => p ≠ 0)]
  intro x; simp

lemma tau_abs_le_one {n : ℕ} {W : Mat n} (hW : W ∈ unitaryGroup (Idx n) ℂ) : ‖tau W‖ ≤ 1 := by
  unfold tau
  rw [norm_mul, norm_inv, norm_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_one]
  calc ‖W.trace‖ ≤ ∑ x, ‖W x x‖ := by unfold Matrix.trace; exact norm_sum_le _ _
    _ ≤ ∑ _x : Idx n, (1 : ℝ) := Finset.sum_le_sum (fun x _ => entry_norm_bound_of_unitary hW x x)
    _ = 2 ^ n := by simp

lemma pauliMat_zero (n : ℕ) : pauliMat (0 : PauliStr n) = 1 := by
  ext x y
  simp only [pauliMat, Pi.zero_apply, Matrix.one_apply]
  have h : ∀ i j : Fin 2, pauli1 0 i j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
  simp_rw [h]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push_neg at hc; exact hxy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg hk])

lemma coord_sq_le {n : ℕ} {MH : Mat n} (hMHh : MHᴴ = MH) :
    ∑ q : NIPauli n, (coord MH q) ^ 2 ≤ (tau (MH * MH)).re := by
  have hc := congrArg Complex.re (tau_complete MH MH)
  rw [Complex.re_sum, sum_pauli_split] at hc
  have hsq : ∀ p : PauliStr n, (tau (pauliMat p * MH) * tau (pauliMat p * MH)).re =
      ((tau (pauliMat p * MH)).re) ^ 2 := by
    intro p
    rw [Complex.mul_re, tau_herm_mul_im (pauliMat_herm p) hMHh]
    ring
  simp only [hsq] at hc
  rw [← hc]
  unfold coord
  have := sq_nonneg ((tau (pauliMat (0 : PauliStr n) * MH)).re)
  linarith

lemma tau_MH_sq_le {n : ℕ} {M : Mat n} (hM : M ∈ unitaryGroup (Idx n) ℂ) :
    (tau (((1 / 2 : ℂ) • (M + Mᴴ)) * ((1 / 2 : ℂ) • (M + Mᴴ)))).re ≤ 1 := by
  have h1 : Mᴴ * M = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hM
  have h2 : M * Mᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hM
  have hM2 : M * M ∈ unitaryGroup (Idx n) ℂ := mul_mem hM hM
  have e : ((1 / 2 : ℂ) • (M + Mᴴ)) * ((1 / 2 : ℂ) • (M + Mᴴ)) =
      (1 / 4 : ℂ) • (M * M + Mᴴ * Mᴴ) + (1 / 2 : ℂ) • (1 : Mat n) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, h1, h2, smul_smul, smul_add]
    module
  rw [e, tau_add, tau_smul, tau_smul, tau_add, tau_one]
  have h3 : (tau (Mᴴ * Mᴴ)).re = (tau (M * M)).re := by
    rw [← Matrix.conjTranspose_mul, tau_star]; simp
  have h4 : (tau (M * M)).re ≤ 1 := (Complex.re_le_norm _).trans (tau_abs_le_one hM2)
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, mul_one, mul_zero,
    sub_zero]
  norm_num
  rw [h3]
  linarith

/-- Frame bound for arbitrary unitary `M`. -/
lemma frame_bound {n T : ℕ} (X : Fin T → Mat n) (hXh : ∀ j, (X j)ᴴ = X j)
    (hXt : ∀ j, tau (X j) = 0) (a : Fin T → Bool) (B : ℝ) (hB : 0 ≤ B)
    (hS : loewnerLE (frameOp a X) (B • (1 : GOp n))) (M : Mat n)
    (hM : M ∈ unitaryGroup (Idx n) ℂ) :
    ∑ j, (if a j then ((tau (X j * M)).re) ^ 2 else 0) ≤ B := by
  set MH : Mat n := (1 / 2 : ℂ) • (M + Mᴴ) with hMH
  have hMHh : MHᴴ = MH := by
    rw [hMH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  set m : NIPauli n → ℝ := coord MH with hm
  have hdot : ∀ j, (tau (X j * M)).re = coord (X j) ⬝ᵥ m := by
    intro j
    rw [re_tau_herm (hXh j) M, ← hMH]
    have hc := tau_complete (X j) MH
    have hre := congrArg Complex.re hc
    rw [← hre, Complex.re_sum, sum_pauli_split]
    have h0 : (tau (pauliMat (0 : PauliStr n) * X j) * tau (pauliMat 0 * MH)).re = 0 := by
      rw [pauliMat_zero, Matrix.one_mul, hXt j, zero_mul, Complex.zero_re]
    rw [h0, zero_add]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro q _
    rw [Complex.mul_re, tau_herm_mul_im (pauliMat_herm q.1) (hXh j),
      tau_herm_mul_im (pauliMat_herm q.1) hMHh]
    simp only [hm, coord]
    ring
  simp_rw [hdot]
  -- quadratic form of the frame operator
  have hq : m ⬝ᵥ (frameOp a X *ᵥ m) = ∑ j, (if a j then (coord (X j) ⬝ᵥ m) ^ 2 else 0) := by
    unfold frameOp
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · unfold rankOne
      rw [Matrix.vecMulVec_mulVec]
      simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · simp
  have hpsd := Matrix.PosSemidef.dotProduct_mulVec_nonneg hS m
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hq] at hpsd
  have hmm : m ⬝ᵥ m ≤ 1 := by
    have := coord_sq_le hMHh
    have h2 := tau_MH_sq_le hM
    rw [← hMH] at h2
    unfold dotProduct
    simp only [hm, ← sq]
    linarith
  nlinarith

end L1
end OneGateComplexity

namespace OneGateComplexity
namespace L1B

noncomputable def wf (c s : ℝ) : ℝ := Real.exp (c * s ^ 2)

noncomputable def clampT (t x : ℝ) : ℝ := max 0 (min x t)

noncomputable def Fw (c y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, wf c s

noncomputable def phi (c t x : ℝ) : ℝ := Fw c (clampT t x)

noncomputable def psi (c t x : ℝ) : ℝ := if 0 < x ∧ x < t then wf c x else 0

lemma wf_cont (c : ℝ) : Continuous (wf c) := by unfold wf; fun_prop

lemma wf_pos (c s : ℝ) : 0 < wf c s := Real.exp_pos _

lemma Fw_hasDeriv (c y : ℝ) : HasDerivAt (Fw c) (wf c y) y :=
  ((wf_cont c).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma Fw_cont (c : ℝ) : Continuous (Fw c) :=
  continuous_iff_continuousAt.mpr (fun y => (Fw_hasDeriv c y).continuousAt)

lemma clampT_cont (t : ℝ) : Continuous (clampT t) := by unfold clampT; fun_prop

lemma phi_cont (c t : ℝ) : Continuous (phi c t) := (Fw_cont c).comp (clampT_cont t)

lemma Fw_zero (c : ℝ) : Fw c 0 = 0 := by simp [Fw]

lemma Fw_nonneg (c : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Fw c y :=
  intervalIntegral.integral_nonneg hy (fun s _ => (wf_pos c s).le)

lemma clampT_nonneg (t x : ℝ) : 0 ≤ clampT t x := le_max_left _ _

lemma phi_nonneg (c t x : ℝ) : 0 ≤ phi c t x := Fw_nonneg c (clampT_nonneg t x)

lemma phi_of_nonpos (c t : ℝ) {x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 0) : phi c t x = 0 := by
  unfold phi clampT
  rw [min_eq_left (hx.trans ht), max_eq_left hx, Fw_zero]

lemma psi_nonneg (c t x : ℝ) : 0 ≤ psi c t x := by
  unfold psi; split_ifs
  · exact (wf_pos c x).le
  · exact le_rfl

lemma psi_le (c t x : ℝ) : psi c t x ≤ if 0 < x ∧ x < t then wf c x else 0 := le_rfl

lemma phi_hasDeriv (c t : ℝ) (ht : 0 < t) {x : ℝ} (h0 : x ≠ 0) (ht' : x ≠ t) :
    HasDerivAt (phi c t) (psi c t x) x := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · -- left of 0: locally constant zero
    have hev : phi c t =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact phi_of_nonpos c t ht.le (le_of_lt hy)
    have : psi c t x = 0 := by unfold psi; rw [if_neg (by intro h; linarith [h.1])]
    rw [this]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne ht' with hlt | hgt
    · have hev : phi c t =ᶠ[nhds x] Fw c := by
        filter_upwards [Ioo_mem_nhds hpos hlt] with y hy
        unfold phi clampT
        rw [min_eq_left hy.2.le, max_eq_right hy.1.le]
      have : psi c t x = wf c x := by unfold psi; rw [if_pos ⟨hpos, hlt⟩]
      rw [this]
      exact (Fw_hasDeriv c x).congr_of_eventuallyEq hev
    · have hev : phi c t =ᶠ[nhds x] fun _ => Fw c t := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        unfold phi clampT
        rw [min_eq_right (le_of_lt hy), max_eq_right ht.le]
      have : psi c t x = 0 := by unfold psi; rw [if_neg (by intro h; linarith [h.2])]
      rw [this]
      exact (hasDerivAt_const x (Fw c t)).congr_of_eventuallyEq hev

/-- `∫_0^m s e^{c s²} ds = (e^{c m²} − 1)/(2c)`. -/
lemma integral_s_wf (c : ℝ) (hc : 0 < c) (m : ℝ) :
    ∫ s in (0 : ℝ)..m, s * wf c s = (wf c m - 1) / (2 * c) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) m, HasDerivAt (fun s => wf c s / (2 * c)) (s * wf c s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => c * s ^ 2) (c * (2 * s)) s := by
      have := (hasDerivAt_pow 2 s).const_mul c
      simpa using this
    have h2 := (h1.exp).div_const (2 * c)
    show HasDerivAt (fun s => Real.exp (c * s ^ 2) / (2 * c)) (s * Real.exp (c * s ^ 2)) s
    exact h2.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [wf]; ring
  · exact (continuous_id.mul (wf_cont c)).intervalIntegrable _ _

/-- `x φ(x) ≥ (w(min(x,t)) − 1)/(2c)` for `x ≥ 0`. -/
lemma x_phi_ge (c t : ℝ) (hc : 0 < c) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    (wf c (min x t) - 1) / (2 * c) ≤ x * phi c t x := by
  have hcl : clampT t x = min x t := by
    unfold clampT; rw [max_eq_right (le_min hx ht.le)]
  unfold phi; rw [hcl]
  set m := min x t with hm
  have hm0 : 0 ≤ m := le_min hx ht.le
  have hmx : m ≤ x := min_le_left _ _
  rw [← integral_s_wf c hc m]
  unfold Fw
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hm0
  · exact (continuous_id.mul (wf_cont c)).intervalIntegrable _ _
  · exact ((continuous_const.mul (wf_cont c))).intervalIntegrable _ _
  · intro s hs
    have := wf_pos c s
    nlinarith [hs.1, hs.2]


lemma level_countable (f₀ W₀ : ℝ) (hz : f₀ ≠ 0 ∨ W₀ ≠ 0) (y : ℝ) :
    {h : ℝ | f₀ * Real.cos h + W₀ * Real.sin h = y}.Countable := by
  set z : ℂ := ⟨f₀, W₀⟩ with hzdef
  have hz0 : z ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [hzdef] at h1 h2
    tauto
  set R := ‖z‖ with hR
  have hRpos : 0 < R := norm_pos_iff.mpr hz0
  set α := Complex.arg z with hα
  have hcos : Real.cos α = f₀ / R := by rw [hα, Complex.cos_arg hz0]
  have hsin : Real.sin α = W₀ / R := by rw [hα, Complex.sin_arg]
  have key : ∀ h, f₀ * Real.cos h + W₀ * Real.sin h = R * Real.cos (h - α) := by
    intro h
    rw [Real.cos_sub, hcos, hsin]
    field_simp
  by_cases hne : {h : ℝ | f₀ * Real.cos h + W₀ * Real.sin h = y}.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hne
    simp only [Set.mem_setOf_eq] at hh₀
    have hsub : {h : ℝ | f₀ * Real.cos h + W₀ * Real.sin h = y} ⊆
        ⋃ k : ℤ, ({h₀ + 2 * k * Real.pi, 2 * α - h₀ + 2 * k * Real.pi} : Set ℝ) := by
      intro h hh
      simp only [Set.mem_setOf_eq] at hh
      rw [key] at hh hh₀
      have hc : Real.cos (h₀ - α) = Real.cos (h - α) := by
        have := hh.trans hh₀.symm
        field_simp at this
        linarith [this]
      obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hc
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨k, ?_⟩
      rcases hk with hk | hk
      · left; linarith
      · right; linarith
    refine Set.Countable.mono hsub (Set.countable_iUnion (fun k => ?_))
    exact (Set.toFinite _).countable
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact Set.countable_empty

lemma psi_meas (c t : ℝ) : Measurable (psi c t) := by
  have : psi c t = Set.indicator (Set.Ioo 0 t) (wf c) := by
    funext x; unfold psi; simp [Set.indicator, Set.mem_Ioo]
  rw [this]
  exact (wf_cont c).measurable.indicator measurableSet_Ioo

lemma psi_bound (c t : ℝ) (hc : 0 < c) (x : ℝ) : |psi c t x| ≤ wf c t := by
  rw [abs_of_nonneg (psi_nonneg c t x)]
  unfold psi
  split_ifs with h
  · unfold wf; apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ t ^ 2 := by nlinarith [h.1, h.2]
    nlinarith
  · exact (wf_pos c t).le

lemma ibp1d (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (f₀ W₀ : ℝ) :
    ∫ h in (0 : ℝ)..(2 * Real.pi),
      (psi c t (f₀ * Real.cos h + W₀ * Real.sin h) *
          (-(f₀ * Real.sin h) + W₀ * Real.cos h) ^ 2 -
        phi c t (f₀ * Real.cos h + W₀ * Real.sin h) * (f₀ * Real.cos h + W₀ * Real.sin h)) = 0 := by
  by_cases hz : f₀ = 0 ∧ W₀ = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  have hz' : f₀ ≠ 0 ∨ W₀ ≠ 0 := by tauto
  set g : ℝ → ℝ := fun h => f₀ * Real.cos h + W₀ * Real.sin h with hg
  set g' : ℝ → ℝ := fun h => -(f₀ * Real.sin h) + W₀ * Real.cos h with hg'
  have dg : ∀ h, HasDerivAt g (g' h) h := by
    intro h
    have := ((Real.hasDerivAt_cos h).const_mul f₀).add ((Real.hasDerivAt_sin h).const_mul W₀)
    exact this.congr_deriv (by ring)
  have dg' : ∀ h, HasDerivAt g' (-(g h)) h := by
    intro h
    have := ((Real.hasDerivAt_sin h).const_mul f₀).neg.add ((Real.hasDerivAt_cos h).const_mul W₀)
    exact this.congr_deriv (by ring)
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgc' : Continuous g' := by rw [hg']; fun_prop
  set Fn : ℝ → ℝ := fun h => phi c t (g h) * g' h with hFn
  have hs : ({h | g h = 0} ∪ {h | g h = t} : Set ℝ).Countable :=
    (level_countable f₀ W₀ hz' 0).union (level_countable f₀ W₀ hz' t)
  have hcont : ContinuousOn Fn (Set.Icc 0 (2 * Real.pi)) :=
    (((phi_cont c t).comp hgc).mul hgc').continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 (2 * Real.pi) \ ({h | g h = 0} ∪ {h | g h = t}),
      HasDerivAt Fn (psi c t (g x) * (g' x) ^ 2 - phi c t (g x) * g x) x := by
    intro x hx
    have hx0 : g x ≠ 0 := fun h => hx.2 (Or.inl h)
    have hxt : g x ≠ t := fun h => hx.2 (Or.inr h)
    have h1 := (phi_hasDeriv c t ht hx0 hxt).comp x (dg x)
    have h2 := h1.mul (dg' x)
    exact h2.congr_deriv (by simp only [Function.comp_apply]; ring)
  have hint : IntervalIntegrable (fun x => psi c t (g x) * (g' x) ^ 2 - phi c t (g x) * g x)
      volume 0 (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun x => psi c t (g x) * (g' x) ^ 2) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine Integrable.bdd_mul (c := wf c t) ?_ ?_ ?_
      · exact ((hgc'.pow 2).intervalIntegrable 0 (2 * Real.pi)).1
      · exact ((psi_meas c t).comp hgc.measurable).aestronglyMeasurable
      · exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact psi_bound c t hc _)
    have h2 : IntervalIntegrable (fun x => phi c t (g x) * g x) volume 0 (2 * Real.pi) :=
      (((phi_cont c t).comp hgc).mul hgc).intervalIntegrable 0 (2 * Real.pi)
    exact h1.sub h2
  have key := integral_eq_of_hasDerivAt_off_countable_of_le Fn
    (fun x => psi c t (g x) * (g' x) ^ 2 - phi c t (g x) * g x) (by positivity) hs hcont hderiv hint
  calc _ = ∫ x in (0 : ℝ)..(2 * Real.pi), (psi c t (g x) * (g' x) ^ 2 - phi c t (g x) * g x) := rfl
    _ = Fn (2 * Real.pi) - Fn 0 := key
    _ = 0 := by simp [hFn, hg, hg', Real.cos_two_pi, Real.sin_two_pi]

end L1B
end OneGateComplexity

namespace OneGateComplexity
namespace L1C

instance angleUnif_prob : IsProbabilityMeasure angleUnif := by
  unfold angleUnif; infer_instance

instance angleLaw_prob (T : ℕ) : IsProbabilityMeasure (angleLaw T) := by
  unfold angleLaw; infer_instance

lemma resample_map {T : ℕ} (j : Fin T) :
    Measure.map (fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2)
      ((angleLaw T).prod angleUnif) = angleLaw T := by
  classical
  have key : ∀ s : Fin T → Set Angle, (∀ i, MeasurableSet (s i)) →
      Measure.map (fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2)
        ((angleLaw T).prod angleUnif) (Set.univ.pi s) = ∏ i, angleUnif (s i) := by
    intro s hs
    rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2) ⁻¹'
        (Set.univ.pi s) = (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
      ext ⟨θ, t⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hij : i = j
          · subst hij; simp
          · have := h i
            rw [Function.update_of_ne hij] at this
            rw [Function.update_of_ne hij]; exact this
        · have := h j; rwa [Function.update_self] at this
      · rintro ⟨h1, h2⟩ i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact h2
        · rw [Function.update_of_ne hij]
          have := h1 i; rwa [Function.update_of_ne hij] at this
    rw [hpre, Measure.prod_prod]
    unfold angleLaw
    rw [Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rw [Function.update_self, measure_univ, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  unfold angleLaw
  exact (Measure.pi_eq key).symm

lemma resample {T : ℕ} (j : Fin T) (F : (Fin T → Angle) → ℝ) (hF : Integrable F (angleLaw T)) :
    ∫ θ, F θ ∂(angleLaw T) =
      ∫ θ, (∫ t, F (Function.update θ j t) ∂angleUnif) ∂(angleLaw T) := by
  classical
  have hmp : MeasurePreserving (fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2)
      ((angleLaw T).prod angleUnif) (angleLaw T) := ⟨measurable_update', resample_map j⟩
  have hint := hmp.integrable_comp_of_integrable hF
  calc ∫ θ, F θ ∂(angleLaw T)
      = ∫ θ, F θ ∂(Measure.map (fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2)
          ((angleLaw T).prod angleUnif)) := by rw [resample_map j]
    _ = ∫ p, (F ∘ fun p : (Fin T → Angle) × Angle => Function.update p.1 j p.2) p
          ∂((angleLaw T).prod angleUnif) := by
        rw [integral_map measurable_update'.aemeasurable]
        · rfl
        · rw [resample_map j]; exact hF.aestronglyMeasurable
    _ = _ := integral_prod _ hint

lemma circle_integral (G : Angle → ℝ) (hG : Integrable G angleUnif) (s : Angle) :
    ∫ t, G t ∂angleUnif =
      (2 * Real.pi)⁻¹ * ∫ h in (0 : ℝ)..(2 * Real.pi), G (s + (h : Angle)) := by
  have h1 : ∫ t, G t ∂angleUnif = ∫ t, G (s + t) ∂angleUnif := by
    unfold angleUnif
    exact (integral_add_left_eq_self G s).symm
  have h2 := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun t => G (s + t))
  rw [zero_add] at h2
  rw [h2, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, h1]
  unfold angleUnif
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

end L1C
end OneGateComplexity

namespace OneGateComplexity
namespace L1D

open L1 L1B L1C

lemma step_cont {n T : ℕ} (P : Fin T → NIPauli n) (m : ℕ) :
    Continuous (fun θ : Fin T → Angle =>
      (if h : m < T then rotStep (withAngles P θ ⟨m, h⟩) else (1 : Mat n))) := by
  by_cases h : m < T
  · simp only [dif_pos h, rotStep, withAngles, rot]
    have hc : Continuous (fun θ : Fin T → Angle => Real.Angle.cos (θ ⟨m, h⟩)) :=
      Real.Angle.continuous_cos.comp (continuous_apply _)
    have hs : Continuous (fun θ : Fin T → Angle => Real.Angle.sin (θ ⟨m, h⟩)) :=
      Real.Angle.continuous_sin.comp (continuous_apply _)
    exact ((Complex.continuous_ofReal.comp hc).smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hs)).smul continuous_const)
  · simp only [dif_neg h]; exact continuous_const

lemma prefix_cont {n T : ℕ} (P : Fin T → NIPauli n) :
    ∀ m : ℕ, Continuous (fun θ : Fin T → Angle => prefixProd rotStep (withAngles P θ) m)
  | 0 => by simp only [prefixProd]; exact continuous_const
  | m + 1 => by
    simp only [prefixProd]
    exact (step_cont P m).mul (prefix_cont P m)

lemma tau_cont {n : ℕ} : Continuous (fun A : Mat n => tau A) := by
  unfold tau
  exact continuous_const.mul (Continuous.matrix_trace continuous_id)

lemma fF_cont {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) : Continuous (fF P V) := by
  unfold fF rotU
  exact Complex.continuous_re.comp (tau_cont.comp (continuous_const.mul (prefix_cont P T)))

lemma WF_cont {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (j : Fin T) :
    Continuous (WF P V j) := by
  unfold WF rotU
  have hX : Continuous (fun θ : Fin T → Angle => Xrot (withAngles P θ) j) := by
    show Continuous (fun θ : Fin T → Angle => (prefixProd rotStep (withAngles P θ) j)ᴴ *
      pauliMat (P j).1 * prefixProd rotStep (withAngles P θ) j)
    have h1 : Continuous (fun θ : Fin T → Angle => (prefixProd rotStep (withAngles P θ) j)ᴴ) :=
      (prefix_cont P j).matrix_conjTranspose
    have h2 : Continuous (fun θ : Fin T → Angle =>
        (prefixProd rotStep (withAngles P θ) j)ᴴ * pauliMat (P j).1) :=
      h1.mul continuous_const
    exact h2.mul (prefix_cont P j)
  have h3 : Continuous (fun θ : Fin T → Angle =>
      prefixProd rotStep (withAngles P θ) T * Xrot (withAngles P θ) j) := (prefix_cont P T).mul hX
  have h4 : Continuous (fun θ : Fin T → Angle =>
      Complex.I • (prefixProd rotStep (withAngles P θ) T * Xrot (withAngles P θ) j)) :=
    h3.const_smul Complex.I
  exact Complex.continuous_re.comp (tau_cont.comp (continuous_const.mul h4))

lemma fF_abs_le {n T : ℕ} (P : Fin T → NIPauli n) (V : UN n) (θ : Fin T → Angle) :
    |fF P V θ| ≤ 1 := by
  unfold fF
  have hu : (V : Mat n)ᴴ * rotU (withAngles P θ) ∈ unitaryGroup (Idx n) ℂ := by
    refine mul_mem ?_ (prefixProd_rot_mem _ _)
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem V.2
  exact (Complex.abs_re_le_norm _).trans (tau_abs_le_one hu)

lemma WF_abs_le {n T : ℕ} (P : Fin T → NIPauli n) (V : UN n) (j : Fin T) (θ : Fin T → Angle) :
    |WF P V j θ| ≤ 1 := by
  unfold WF
  rw [Matrix.mul_smul, tau_smul]
  have hu : (V : Mat n)ᴴ * (rotU (withAngles P θ) * Xrot (withAngles P θ) j) ∈
      unitaryGroup (Idx n) ℂ := by
    refine mul_mem ?_ (mul_mem (prefixProd_rot_mem _ _) ?_)
    · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem V.2
    · rw [Xrot_eq]
      refine mul_mem (mul_mem ?_ ?_) (prefixProd_rot_mem _ _)
      · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem (prefixProd_rot_mem _ _)
      · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliMat_herm, pauliMat_sq]
  calc |(Complex.I * tau ((V : Mat n)ᴴ * (rotU (withAngles P θ) * Xrot (withAngles P θ) j))).re|
      ≤ ‖Complex.I * tau ((V : Mat n)ᴴ * (rotU (withAngles P θ) * Xrot (withAngles P θ) j))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ 1 := by rw [norm_mul, Complex.norm_I, one_mul]; exact tau_abs_le_one hu

lemma Fw_mono (c : ℝ) {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) : Fw c y ≤ Fw c t := by
  unfold Fw
  have h := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := y) (c := t)
    ((wf_cont c).intervalIntegrable (μ := MeasureTheory.volume) 0 y)
    ((wf_cont c).intervalIntegrable (μ := MeasureTheory.volume) y t)
  have : 0 ≤ ∫ s in y..t, wf c s := intervalIntegral.integral_nonneg hyt (fun s _ => (wf_pos c s).le)
  linarith

lemma phi_le (c t : ℝ) (ht : 0 ≤ t) (x : ℝ) : phi c t x ≤ Fw c t := by
  unfold phi
  exact Fw_mono c (clampT_nonneg t x) (max_le ht (min_le_right _ _))

end L1D
end OneGateComplexity

namespace OneGateComplexity
namespace L1D

open L1 L1B L1C

/-- The integration-by-parts integrand at coordinate `j`. -/
noncomputable def Yj {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n)
    (a : Fin T → (Fin T → Angle) → Bool) (c t : ℝ) (j : Fin T) (θ : Fin T → Angle) : ℝ :=
  if a j θ then psi c t (fF P V θ) * (WF P V j θ) ^ 2 - phi c t (fF P V θ) * fF P V θ else 0

lemma meas_true {T : ℕ} {g : (Fin T → Angle) → Bool} (hg : Measurable g) :
    MeasurableSet {θ | g θ = true} := hg (measurableSet_singleton true)

lemma Yj_meas {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n)
    (a : Fin T → (Fin T → Angle) → Bool) (ha : ∀ j, Measurable (a j)) (c t : ℝ) (j : Fin T) :
    Measurable (Yj P V a c t j) := by
  unfold Yj
  refine Measurable.ite (meas_true (ha j)) ?_ measurable_const
  exact (((psi_meas c t).comp (fF_cont P V).measurable).mul
    ((WF_cont P V j).measurable.pow_const 2)).sub
    (((phi_cont c t).comp (fF_cont P V)).measurable.mul (fF_cont P V).measurable)

lemma Yj_bound {n T : ℕ} (P : Fin T → NIPauli n) (V : UN n)
    (a : Fin T → (Fin T → Angle) → Bool) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (j : Fin T)
    (θ : Fin T → Angle) : |Yj P V a c t j θ| ≤ wf c t + Fw c t := by
  unfold Yj
  have h1 := fF_abs_le P V θ
  have h2 := WF_abs_le P V j θ
  have h3 := psi_bound c t hc (fF P V θ)
  have h4 := phi_le c t ht.le (fF P V θ)
  have h5 := phi_nonneg c t (fF P V θ)
  have h6 := psi_nonneg c t (fF P V θ)
  have hw := wf_pos c t
  have hF := Fw_nonneg c ht.le
  split_ifs
  · rw [abs_le] at h1 h2 ⊢
    rw [abs_of_nonneg h6] at h3
    have hW2 : (WF P V j θ) ^ 2 ≤ 1 := by nlinarith
    have hW0 : 0 ≤ (WF P V j θ) ^ 2 := sq_nonneg _
    constructor <;> nlinarith [mul_le_mul h3 hW2 hW0 hw.le]
  · simp only [abs_zero]; positivity

lemma bdd_integrable {T : ℕ} {μ : Measure (Fin T → Angle)} [IsFiniteMeasure μ]
    (g : (Fin T → Angle) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ θ, |g θ| ≤ C) :
    Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ (fun θ => by
    rw [Real.norm_eq_abs]; exact hC θ))

lemma EY_zero {n T : ℕ} (P : Fin T → NIPauli n) (V : UN n)
    (a : Fin T → (Fin T → Angle) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_inv : ∀ (j : Fin T) (θ : Fin T → Angle) (t : Angle), a j (Function.update θ j t) = a j θ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (j : Fin T) :
    ∫ θ, Yj P V a c t j θ ∂(angleLaw T) = 0 := by
  have hint : Integrable (Yj P V a c t j) (angleLaw T) :=
    bdd_integrable _ (Yj_meas P V a ha_meas c t j) _ (Yj_bound P V a c t hc ht j)
  rw [resample j _ hint]
  have hinner : ∀ θ : Fin T → Angle,
      ∫ t', Yj P V a c t j (Function.update θ j t') ∂angleUnif = 0 := by
    intro θ
    have hG : Integrable (fun t' => Yj P V a c t j (Function.update θ j t')) angleUnif := by
      refine (integrable_const (wf c t + Fw c t)).mono'
        ((Yj_meas P V a ha_meas c t j).comp (measurable_update θ)).aestronglyMeasurable
        (ae_of_all _ (fun t' => ?_))
      rw [Real.norm_eq_abs]; exact Yj_bound P V a c t hc ht j _
    rw [circle_integral _ hG (θ j)]
    have e : ∀ h : ℝ, Yj P V a c t j (Function.update θ j (θ j + (h : Angle))) =
        if a j θ then
          (psi c t (fF P V θ * Real.cos h + WF P V j θ * Real.sin h) *
              (-(fF P V θ * Real.sin h) + WF P V j θ * Real.cos h) ^ 2 -
            phi c t (fF P V θ * Real.cos h + WF P V j θ * Real.sin h) *
              (fF P V θ * Real.cos h + WF P V j θ * Real.sin h)) else 0 := by
      intro h
      unfold Yj
      rw [ha_inv, fF_update, WF_update]
      have e1 : Real.cos h * fF P V θ + Real.sin h * WF P V j θ =
          fF P V θ * Real.cos h + WF P V j θ * Real.sin h := by ring
      have e2 : Real.cos h * WF P V j θ - Real.sin h * fF P V θ =
          -(fF P V θ * Real.sin h) + WF P V j θ * Real.cos h := by ring
      rw [e1, e2]
    simp_rw [e]
    by_cases hj : a j θ = true
    · simp only [hj, if_true]
      rw [ibp1d c t hc ht, mul_zero]
    · simp only [hj, if_false, Bool.false_eq_true]
      simp
  simp_rw [hinner]
  simp

end L1D
end OneGateComplexity

namespace OneGateComplexity
namespace L1D

open L1 L1B L1C

lemma tau_sub {n : ℕ} (A B : Mat n) : tau (A - B) = tau A - tau B := by
  simp [tau, Matrix.trace_sub, mul_sub]

lemma d2_imp {n : ℕ} (U V : Mat n) (hU : U ∈ unitaryGroup (Idx n) ℂ)
    (hV : V ∈ unitaryGroup (Idx n) ℂ) (h : d2 U V ≤ 1) : 1 / 2 ≤ (tau (Vᴴ * U)).re := by
  unfold d2 hsNorm at h
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  have e : (U - V)ᴴ * (U - V) = (1 + 1 : Mat n) - (Uᴴ * V + Vᴴ * U) := by
    rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub, hUU, hVV]
    abel
  have h3 : (tau (Uᴴ * V)).re = (tau (Vᴴ * U)).re := by
    have : Uᴴ * V = (Vᴴ * U)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this, tau_star]; simp
  have hre : (tau ((U - V)ᴴ * (U - V))).re = 2 - 2 * (tau (Vᴴ * U)).re := by
    rw [e, tau_sub, tau_add, tau_add, tau_one, Complex.sub_re, Complex.add_re, Complex.add_re, h3]
    simp; ring
  rw [hre] at h
  by_contra hcon
  push_neg at hcon
  have : 1 < Real.sqrt (2 - 2 * (tau (Vᴴ * U)).re) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  linarith

lemma int_ite_one {T : ℕ} (μ : Measure (Fin T → Angle)) (p : (Fin T → Angle) → Prop)
    [DecidablePred p] (hp : MeasurableSet {θ | p θ}) :
    ∫ θ, (if p θ then (1 : ℝ) else 0) ∂μ = μ.real {θ | p θ} := by
  have : (fun θ => if p θ then (1 : ℝ) else 0) = Set.indicator {θ | p θ} 1 := by
    funext θ; simp [Set.indicator]
  rw [this, integral_indicator_one hp]

lemma selCount_cast {T : ℕ} (b : Fin T → Bool) :
    (selCount b : ℝ) = ∑ j, (if b j then (1 : ℝ) else 0) := by
  unfold selCount; push_cast; rfl

end L1D
end OneGateComplexity

namespace OneGateComplexity
namespace L1D

open L1 L1B L1C

lemma IsmulU_mem {n : ℕ} {A : Mat n} (hA : A ∈ unitaryGroup (Idx n) ℂ) :
    Complex.I • A ∈ unitaryGroup (Idx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : Aᴴ * A = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hA
  rw [h1]
  have : star Complex.I * Complex.I = 1 := by simp
  rw [this, one_smul]

lemma WF_eq_tau {n T : ℕ} (P : Fin T → NIPauli n) (V : Mat n) (j : Fin T) (θ : Fin T → Angle) :
    WF P V j θ = (tau (Xrot (withAngles P θ) j *
      (Complex.I • (Vᴴ * rotU (withAngles P θ))))).re := by
  unfold WF
  rw [Matrix.mul_smul, Matrix.mul_smul, tau_smul, tau_smul, tau_mul_comm (Xrot _ j),
    Matrix.mul_assoc]

lemma pointwise {n T : ℕ} (P : Fin T → NIPauli n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Angle) → Bool)
    (hS : ∀ θ : Fin T → Angle,
      loewnerLE (frameOp (fun j => a j θ) (Xrot (withAngles P θ))) (B • (1 : GOp n)))
    (V : UN n) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (hcB : (T : ℝ) / 2 / (2 * c) = B)
    (θ : Fin T → Angle) :
    wf c t * (if t ≤ fF P V θ then (1 : ℝ) else 0) + (∑ j, Yj P V a c t j θ) / B ≤
      wf c t * (if (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2 then (1 : ℝ) else 0) + 1 := by
  set F := fF P V θ with hF
  set K := (selCount (fun j => a j θ) : ℝ) with hKdef
  have hK : K = ∑ j, (if a j θ then (1 : ℝ) else 0) := selCount_cast _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set S2 := ∑ j, (if a j θ then (WF P V j θ) ^ 2 else 0) with hS2def
  have hY : ∑ j, Yj P V a c t j θ = psi c t F * S2 - K * (phi c t F * F) := by
    rw [hK, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold Yj
    split_ifs <;> ring
  have hM : Complex.I • ((V : Mat n)ᴴ * rotU (withAngles P θ)) ∈ unitaryGroup (Idx n) ℂ := by
    apply IsmulU_mem
    refine mul_mem ?_ (prefixProd_rot_mem _ _)
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem V.2
  have hS2 : S2 ≤ B := by
    have := frame_bound (Xrot (withAngles P θ)) (Xrot_herm _) (tau_Xrot _) (fun j => a j θ) B
      hB.le (hS θ) _ hM
    rw [hS2def]
    simp_rw [WF_eq_tau P (V : Mat n) _ θ]
    exact this
  have hψ0 := psi_nonneg c t F
  set L := if (T : ℝ) / 2 ≤ K ∧ 0 ≤ F then wf c (min F t) - 1 else 0 with hL
  have hKL : B * L ≤ K * (phi c t F * F) := by
    have hφF : 0 ≤ phi c t F * F := by
      rcases le_or_gt F 0 with hF0 | hF0
      · rw [phi_of_nonpos c t ht.le hF0, zero_mul]
      · exact mul_nonneg (phi_nonneg c t F) hF0.le
    rw [hL]
    split_ifs with hcond
    · have hx := x_phi_ge c t hc ht hcond.2
      have hw1 : 0 ≤ wf c (min F t) - 1 := by
        unfold wf; have := Real.add_one_le_exp (c * (min F t) ^ 2)
        have : 0 ≤ c * (min F t) ^ 2 := by positivity
        linarith
      have h1 : B * (wf c (min F t) - 1) = (T : ℝ) / 2 * ((wf c (min F t) - 1) / (2 * c)) := by
        rw [← hcB]; field_simp
      rw [h1]
      have h2 : 0 ≤ (wf c (min F t) - 1) / (2 * c) := by positivity
      calc (T : ℝ) / 2 * ((wf c (min F t) - 1) / (2 * c))
          ≤ (T : ℝ) / 2 * (F * phi c t F) := mul_le_mul_of_nonneg_left hx (by positivity)
        _ ≤ K * (F * phi c t F) := mul_le_mul_of_nonneg_right hcond.1 (by nlinarith)
        _ = K * (phi c t F * F) := by ring
    · rw [mul_zero]; exact mul_nonneg hK0 hφF
  have hD : wf c t * (if t ≤ F then (1 : ℝ) else 0) + psi c t F - L ≤
      wf c t * (if K < (T : ℝ) / 2 then (1 : ℝ) else 0) + 1 := by
    have hwt := wf_pos c t
    have hψle := psi_bound c t hc F
    rw [abs_of_nonneg hψ0] at hψle
    have hp0 : ¬(0 < F ∧ F < t) → psi c t F = 0 := fun h => by unfold psi; rw [if_neg h]
    rw [hL]
    by_cases hbad : K < (T : ℝ) / 2
    · have hnot : ¬((T : ℝ) / 2 ≤ K ∧ 0 ≤ F) := fun h => by linarith [h.1]
      simp only [hbad, hnot, if_true, if_false]
      by_cases hFt : t ≤ F
      · have : psi c t F = 0 := hp0 (fun h => by linarith [h.2])
        simp only [hFt, if_true, this]; linarith
      · simp only [hFt, if_false]; linarith
    · have hgood : (T : ℝ) / 2 ≤ K := by push_neg at hbad; exact hbad
      simp only [hbad, if_false]
      by_cases hF0 : 0 ≤ F
      · simp only [hgood, hF0, and_self, if_true]
        by_cases hFt : t ≤ F
        · have : psi c t F = 0 := hp0 (fun h => by linarith [h.2])
          simp only [hFt, if_true, this, min_eq_right hFt]; linarith
        · push_neg at hFt
          simp only [not_le.mpr hFt, if_false, min_eq_left hFt.le]
          by_cases hF0' : 0 < F
          · have : psi c t F = wf c F := by unfold psi; rw [if_pos ⟨hF0', hFt⟩]
            rw [this]; linarith
          · have : psi c t F = 0 := hp0 (fun h => hF0' h.1)
            have hF00 : F = 0 := le_antisymm (not_lt.mp hF0') hF0
            rw [this, hF00]; unfold wf; simp
      · have hnot : ¬((T : ℝ) / 2 ≤ K ∧ 0 ≤ F) := fun h => hF0 h.2
        push_neg at hF0
        have hnt : ¬ t ≤ F := by intro h; linarith
        have : psi c t F = 0 := hp0 (fun h => by linarith [h.1])
        simp only [hnot, hnt, if_false, this]; linarith
  have hYB : (∑ j, Yj P V a c t j θ) / B ≤ psi c t F - L := by
    rw [div_le_iff₀ hB, hY]
    nlinarith [mul_le_mul_of_nonneg_left hS2 hψ0]
  linarith

end L1D
end OneGateComplexity

namespace OneGateComplexity
namespace L1D

open L1 L1B L1C

lemma selCount_meas {T : ℕ} (a : Fin T → (Fin T → Angle) → Bool) (ha : ∀ j, Measurable (a j)) :
    Measurable (fun θ : Fin T → Angle => (selCount (fun j => a j θ) : ℝ)) := by
  have : (fun θ : Fin T → Angle => (selCount (fun j => a j θ) : ℝ)) =
      fun θ => ∑ j, (if a j θ then (1 : ℝ) else 0) := by
    funext θ; exact selCount_cast _
  rw [this]
  exact Finset.measurable_sum _ (fun j _ =>
    Measurable.ite (meas_true (ha j)) measurable_const measurable_const)

theorem lemma1_main (n T : ℕ) (P : Fin T → NIPauli n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Angle) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_inv : ∀ (j : Fin T) (θ : Fin T → Angle) (t : Angle), a j (Function.update θ j t) = a j θ)
    (hS : ∀ θ : Fin T → Angle,
      loewnerLE (frameOp (fun j => a j θ) (Xrot (withAngles P θ))) (B • (1 : GOp n)))
    (V : UN n) :
    (angleLaw T).real {θ | d2 (rotU (withAngles P θ)) (V : Mat n) ≤ 1} ≤
      (angleLaw T).real {θ | (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2} +
        Real.exp (-(T : ℝ) / (16 * B)) := by
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · subst hT0
    have h1 : (angleLaw 0).real {θ | d2 (rotU (withAngles P θ)) (V : Mat n) ≤ 1} ≤ 1 :=
      measureReal_le_one
    have h2 : 0 ≤ (angleLaw 0).real {θ | (selCount (fun j => a j θ) : ℝ) < ((0 : ℕ) : ℝ) / 2} :=
      measureReal_nonneg
    have h3 : Real.exp (-((0 : ℕ) : ℝ) / (16 * B)) = 1 := by simp
    rw [h3]; linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  set c := (T : ℝ) / (4 * B) with hc
  set t : ℝ := 1 / 2 with ht
  have hcpos : 0 < c := by positivity
  have htpos : (0 : ℝ) < t := by norm_num
  have hcB : (T : ℝ) / 2 / (2 * c) = B := by rw [hc]; field_simp; ring
  set μ := angleLaw T with hμ
  have hYint : ∀ j, Integrable (Yj P V a c t j) μ := fun j =>
    bdd_integrable _ (Yj_meas P V a ha_meas c t j) _ (Yj_bound P V a c t hcpos htpos j)
  have hEY : ∫ θ, (∑ j, Yj P V a c t j θ) ∂μ = 0 := by
    rw [integral_finset_sum _ (fun j _ => hYint j)]
    exact Finset.sum_eq_zero (fun j _ => EY_zero P V a ha_meas ha_inv c t hcpos htpos j)
  have hmF : MeasurableSet {θ : Fin T → Angle | t ≤ fF P V θ} :=
    measurableSet_le measurable_const (fF_cont P V).measurable
  have hmK : MeasurableSet {θ : Fin T → Angle | (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2} :=
    measurableSet_lt (selCount_meas a ha_meas) measurable_const
  have hI1 : Integrable (fun θ : Fin T → Angle => (if t ≤ fF P V θ then (1 : ℝ) else 0)) μ :=
    bdd_integrable _ (Measurable.ite hmF measurable_const measurable_const) 1
      (fun θ => by split_ifs <;> simp)
  have hI2 : Integrable (fun θ : Fin T → Angle =>
      (if (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2 then (1 : ℝ) else 0)) μ :=
    bdd_integrable _ (Measurable.ite hmK measurable_const measurable_const) 1
      (fun θ => by split_ifs <;> simp)
  have hYs : Integrable (fun θ => ∑ j, Yj P V a c t j θ) μ := integrable_finset_sum _ (fun j _ => hYint j)
  have hmono : ∫ θ, (wf c t * (if t ≤ fF P V θ then (1 : ℝ) else 0) +
        (∑ j, Yj P V a c t j θ) / B) ∂μ ≤
      ∫ θ, (wf c t * (if (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2 then (1 : ℝ) else 0) + 1)
        ∂μ :=
    integral_mono ((hI1.const_mul (wf c t)).add (hYs.div_const B))
      ((hI2.const_mul (wf c t)).add (integrable_const (1 : ℝ)))
      (fun θ => pointwise P B hB a hS V c t hcpos htpos hcB θ)
  rw [integral_add (hI1.const_mul (wf c t)) (hYs.div_const B),
    integral_add (hI2.const_mul (wf c t)) (integrable_const (1 : ℝ)),
    integral_const_mul, integral_const_mul, integral_div, hEY,
    int_ite_one μ _ hmF, int_ite_one μ _ hmK, integral_const, probReal_univ, one_smul,
    zero_div, add_zero] at hmono
  -- hmono : wf c t * μ.real {t ≤ f} ≤ wf c t * μ.real {bad} + 1
  have hwt : 0 < wf c t := wf_pos c t
  have hsub : {θ : Fin T → Angle | d2 (rotU (withAngles P θ)) (V : Mat n) ≤ 1} ⊆
      {θ | t ≤ fF P V θ} := by
    intro θ hθ
    exact d2_imp _ _ (prefixProd_rot_mem _ _) V.2 hθ
  have hle := measureReal_mono (μ := μ) hsub
  have hw : wf c t = Real.exp ((T : ℝ) / (16 * B)) := by
    unfold wf; rw [hc, ht]; congr 1; ring
  have hexp : Real.exp (-(T : ℝ) / (16 * B)) = 1 / wf c t := by
    rw [hw, neg_div, Real.exp_neg, one_div]
  rw [hexp]
  have key : wf c t * μ.real {θ | t ≤ fF P V θ} ≤
      wf c t * (μ.real {θ | (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2} + 1 / wf c t) := by
    rw [mul_add, mul_one_div_cancel hwt.ne']; linarith
  have := le_of_mul_le_mul_left key hwt
  linarith

end L1D
end OneGateComplexity

open OneGateComplexity

/-- Lemma 1 (arXiv:2609.17457v1, p. 7). -/
theorem solution (n T : ℕ) (P : Fin T → NIPauli n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Angle) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_inv : ∀ (j : Fin T) (θ : Fin T → Angle) (t : Angle), a j (Function.update θ j t) = a j θ)
    (hS : ∀ θ : Fin T → Angle,
      loewnerLE (frameOp (fun j => a j θ) (Xrot (withAngles P θ))) (B • (1 : GOp n)))
    (V : UN n) :
    (angleLaw T).real {θ | d2 (rotU (withAngles P θ)) (V : Mat n) ≤ 1} ≤
      (angleLaw T).real {θ | (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2} +
        Real.exp (-(T : ℝ) / (16 * B)) :=
  L1D.lemma1_main n T P B hB a ha_meas ha_inv hS V
