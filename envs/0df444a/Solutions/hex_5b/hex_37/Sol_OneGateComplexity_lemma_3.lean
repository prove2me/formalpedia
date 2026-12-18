-- Prove2me | solution 1 for OneGateComplexity.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:35.4462+00:00
-- url     : https://prove2.me/submissions/fb004213-bf0a-4b26-9ae0-591258527748

import Mathlib
import Definitions.hex_5b.hex_f1.Def_OneGateComplexity_Flow
import Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations

open Matrix MeasureTheory
open scoped ENNReal RealInnerProductSpace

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
namespace L3

/-- Agreement of two basis states off the two qubits of `e`. -/
def AgreeOff {n : ℕ} (e : Pair n) (x y : Idx n) : Prop :=
  ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k

lemma pair_ne {n : ℕ} (e : Pair n) : e.1.1 ≠ e.1.2 := ne_of_lt e.2

open Classical in
lemma embed2_apply {n : ℕ} (e : Pair n) (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (x y : Idx n) :
    embed2 e g x y = if AgreeOff e x y then g (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0 := by
  unfold embed2 AgreeOff
  split_ifs <;> rfl

/-- The basis state obtained from `x` by setting the two qubits of `e` to `u`. -/
def upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : Idx n :=
  Function.update (Function.update x e.1.1 u.1) e.1.2 u.2

lemma upd_fst {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.1 = u.1 := by
  unfold upd
  rw [Function.update_of_ne (pair_ne e), Function.update_self]

lemma upd_snd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.2 = u.2 := by
  unfold upd
  rw [Function.update_self]

lemma upd_other {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) (k : Fin n)
    (h1 : k ≠ e.1.1) (h2 : k ≠ e.1.2) : upd e x u k = x k := by
  unfold upd
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

lemma agree_symm {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y) : AgreeOff e y x :=
  fun k h1 h2 => (h k h1 h2).symm

lemma agree_trans {n : ℕ} {e : Pair n} {x y z : Idx n} (h : AgreeOff e x y) (h' : AgreeOff e y z) :
    AgreeOff e x z :=
  fun k h1 h2 => (h k h1 h2).trans (h' k h1 h2)

lemma agree_upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : AgreeOff e (upd e x u) x :=
  fun k h1 h2 => upd_other e x u k h1 h2

open Classical in
lemma sum_fiber {n : ℕ} (e : Pair n) (x : Idx n) (F : Idx n → ℂ) :
    ∑ z, (if AgreeOff e z x then F z else 0) = ∑ u, F (upd e x u) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => (z e.1.1, z e.1.2)) (upd e x) ?_ ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_univ _
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agree_upd e x u
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]
  · intro u _
    simp only [upd_fst, upd_snd]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]

lemma eq_of_agree {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y)
    (h1 : x e.1.1 = y e.1.1) (h2 : x e.1.2 = y e.1.2) : x = y := by
  funext k
  by_cases k2 : k = e.1.2
  · subst k2; exact h2
  by_cases k1 : k = e.1.1
  · subst k1; exact h1
  exact h k k1 k2

open Classical in
lemma embed2_unitary {n : ℕ} (e : Pair n) (g : U4) :
    (embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ *
      embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  have hg : star (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.star_eq_conjTranspose] at hg
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, embed2_apply]
  by_cases hxy : AgreeOff e x y
  · have : ∀ z, (star (if AgreeOff e z x then (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)
          else 0) * if AgreeOff e z y then (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2)
          else 0) = if AgreeOff e z x then
            star ((g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2) else 0 := by
      intro z
      by_cases hz : AgreeOff e z x
      · rw [if_pos hz, if_pos (agree_trans hz hxy), if_pos hz]
      · rw [if_neg hz, if_neg hz, star_zero, zero_mul]
    simp_rw [this]
    rw [sum_fiber e x (fun z => star ((g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2))]
    simp only [upd_fst, upd_snd]
    have h2 := congrFun (congrFun hg (x e.1.1, x e.1.2)) (y e.1.1, y e.1.2)
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.conjTranspose_apply] at h2
    have hsum : ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℂ) (u.1, u.2) (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℂ) (u.1, u.2) (y e.1.1, y e.1.2) =
        ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℂ) u (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℂ) u (y e.1.1, y e.1.2) := rfl
    rw [hsum, h2]
    simp only [Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      exact eq_of_agree hxy (congrArg Prod.fst h') (congrArg Prod.snd h')
  · have hne : x ≠ y := by
      rintro rfl; exact hxy (fun _ _ _ => rfl)
    rw [Matrix.one_apply, if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : AgreeOff e z x
    · rw [if_neg (fun h => hxy (agree_trans (agree_symm hz) h)), mul_zero]
    · rw [if_neg hz, star_zero, zero_mul]

lemma gateMat_mem {n : ℕ} (G : Gate n) : gateMat G ∈ Matrix.unitaryGroup (Idx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact embed2_unitary G.1 G.2

lemma prefixProd_mem {n T : ℕ} (ω : Fin T → Gate n) :
    ∀ m : ℕ, prefixProd gateMat ω m ∈ Matrix.unitaryGroup (Idx n) ℂ
  | 0 => by simp [prefixProd]
  | m + 1 => by
    simp only [prefixProd]
    refine mul_mem ?_ (prefixProd_mem ω m)
    split_ifs
    · exact gateMat_mem _
    · exact one_mem _


end L3
end OneGateComplexity

namespace OneGateComplexity
namespace L3

open L1

open Classical in
lemma embed2_mul {n : ℕ} (e : Pair n) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 e (A * B) = embed2 e A * embed2 e B := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [embed2_apply]
  by_cases hxy : AgreeOff e x y
  · rw [if_pos hxy]
    have : ∀ z, ((if AgreeOff e x z then A (x e.1.1, x e.1.2) (z e.1.1, z e.1.2) else 0) *
        if AgreeOff e z y then B (z e.1.1, z e.1.2) (y e.1.1, y e.1.2) else 0) =
        if AgreeOff e z x then A (x e.1.1, x e.1.2) (z e.1.1, z e.1.2) *
          B (z e.1.1, z e.1.2) (y e.1.1, y e.1.2) else 0 := by
      intro z
      by_cases hz : AgreeOff e z x
      · rw [if_pos (agree_symm hz), if_pos (agree_trans hz hxy), if_pos hz]
      · rw [if_neg (fun h => hz (agree_symm h)), if_neg hz, zero_mul]
    simp_rw [this]
    rw [sum_fiber e x (fun z => A (x e.1.1, x e.1.2) (z e.1.1, z e.1.2) *
          B (z e.1.1, z e.1.2) (y e.1.1, y e.1.2))]
    simp only [upd_fst, upd_snd]
    rw [Matrix.mul_apply]
  · rw [if_neg hxy]
    symm
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : AgreeOff e x z
    · rw [if_neg (fun h => hxy (agree_trans hz h)), mul_zero]
    · rw [if_neg hz, zero_mul]

open Classical in
lemma embed2_one {n : ℕ} (e : Pair n) :
    embed2 e (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  ext x y
  rw [embed2_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : AgreeOff e x y
  · rw [if_pos hxy]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (eq_of_agree hxy (congrArg Prod.fst h') (congrArg Prod.snd h'))
  · rw [if_neg hxy, if_neg]
    rintro rfl; exact hxy (fun _ _ _ => rfl)

open Classical in
lemma embed2_add {n : ℕ} (e : Pair n) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 e (A + B) = embed2 e A + embed2 e B := by
  ext x y
  simp only [Matrix.add_apply, embed2_apply]
  split_ifs <;> simp

open Classical in
lemma embed2_smul {n : ℕ} (e : Pair n) (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 e (c • A) = c • embed2 e A := by
  ext x y
  simp only [Matrix.smul_apply, embed2_apply]
  split_ifs <;> simp

lemma pauli1_zero_apply (i j : Fin 2) : pauli1 0 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli1]

open Classical in
lemma embed2_localPauli {n : ℕ} (e : Pair n) (ab : Fin 4 × Fin 4) :
    embed2 e (localPauli ab) = pauliMat (pairPauliStr e ab) := by
  ext x y
  rw [embed2_apply]
  unfold pauliMat pairPauliStr localPauli
  simp only [Matrix.kroneckerMap_apply]
  have he : e.1.1 ≠ e.1.2 := pair_ne e
  by_cases hxy : AgreeOff e x y
  · rw [if_pos hxy]
    set g : Fin n → ℂ := fun k => pauli1 (if k = e.1.1 then ab.1 else if k = e.1.2 then ab.2 else 0)
      (x k) (y k) with hg
    have h1 : e.1.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have h2 : e.1.2 ∈ (Finset.univ : Finset (Fin n)).erase e.1.1 :=
      Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ g h1, ← Finset.mul_prod_erase _ g h2]
    have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase e.1.1).erase e.1.2, g k = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hk2 : k ≠ e.1.2 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ e.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [hg, if_neg hk1, if_neg hk2]
      rw [pauli1_zero_apply, if_pos (hxy k hk1 hk2)]
    rw [hrest, mul_one]
    have hg1 : g e.1.1 = pauli1 ab.1 (x e.1.1) (y e.1.1) := by simp [hg]
    have hg2 : g e.1.2 = pauli1 ab.2 (x e.1.2) (y e.1.2) := by simp [hg, Ne.symm he]
    rw [hg1, hg2]
  · rw [if_neg hxy]
    obtain ⟨k, hk1, hk2, hk⟩ : ∃ k, k ≠ e.1.1 ∧ k ≠ e.1.2 ∧ x k ≠ y k := by
      by_contra hc; push_neg at hc; exact hxy (fun k h1 h2 => hc k h1 h2)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [if_neg hk1, if_neg hk2, pauli1_zero_apply, if_neg hk]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli1_conjT (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.conjTranspose_apply]

lemma localPauli_sq (ab : Fin 4 × Fin 4) : localPauli ab * localPauli ab = 1 := by
  unfold localPauli
  rw [← Matrix.mul_kronecker_mul, pauli1_mul_self, pauli1_mul_self, Matrix.one_kronecker_one]

lemma localPauli_herm (ab : Fin 4 × Fin 4) : (localPauli ab)ᴴ = localPauli ab := by
  unfold localPauli
  rw [Matrix.conjTranspose_kronecker, pauli1_conjT, pauli1_conjT]

lemma cs_mul4 (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hQ : Q * Q = 1) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + b • Q) * (c • 1 + d • Q) =
      (a * c + b * d) • 1 + (a * d + b * c) • Q := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hQ]
  rw [add_smul, add_smul, mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

lemma localRot_mem (ab : Fin 4 × Fin 4) (h : ℝ) :
    localRot ab h ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold localRot
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    localPauli_herm, Matrix.conjTranspose_one]
  have hc : star (((Real.cos h : ℝ) : ℂ)) = ((Real.cos h : ℝ) : ℂ) := Complex.conj_ofReal _
  have hs : star (Complex.I * ((Real.sin h : ℝ) : ℂ)) = -(Complex.I * ((Real.sin h : ℝ) : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hc, hs, cs_mul4 _ (localPauli_sq ab)]
  have e1 : ((Real.cos h : ℝ) : ℂ) * ((Real.cos h : ℝ) : ℂ) +
      (Complex.I * ((Real.sin h : ℝ) : ℂ)) * -(Complex.I * ((Real.sin h : ℝ) : ℂ)) = 1 := by
    have := Real.cos_sq_add_sin_sq h
    have h2 : ((Real.cos h : ℝ) : ℂ) * ((Real.cos h : ℝ) : ℂ) +
        (Complex.I * ((Real.sin h : ℝ) : ℂ)) * -(Complex.I * ((Real.sin h : ℝ) : ℂ)) =
        ((Real.cos h ^ 2 + Real.sin h ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h2, this]; simp
  have e2 : ((Real.cos h : ℝ) : ℂ) * -(Complex.I * ((Real.sin h : ℝ) : ℂ)) +
      (Complex.I * ((Real.sin h : ℝ) : ℂ)) * ((Real.cos h : ℝ) : ℂ) = 0 := by ring
  rw [e1, e2, one_smul, zero_smul, add_zero]

end L3
end OneGateComplexity

namespace OneGateComplexity
namespace L3

open L1

/-- The flow element `e^{ihP_e}` as an element of `U(4)`. -/
noncomputable def Rg {n : ℕ} (pe : PairPauliChoice n) (e : Pair n) (h : ℝ) : U4 :=
  ⟨localRot (pe e).1 h, localRot_mem _ _⟩

/-- One gate moved along the flow: `G ↦ G e^{ihP_e}`. -/
noncomputable def flowG {n : ℕ} (pe : PairPauliChoice n) (h : ℝ) (G : Gate n) : Gate n :=
  (G.1, G.2 * Rg pe G.1 h)

/-- The path moved along the flow of gate `j`. -/
noncomputable def flow {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (h : ℝ)
    (ω : Fin T → Gate n) : Fin T → Gate n :=
  Function.update ω j (flowG pe h (ω j))

lemma gateMat_flowG {n : ℕ} (pe : PairPauliChoice n) (h : ℝ) (G : Gate n) :
    gateMat (flowG pe h G) = gateMat G *
      (((Real.cos h : ℝ) : ℂ) • (1 : Mat n) + (Complex.I * ((Real.sin h : ℝ) : ℂ)) • pairPauli pe G.1) := by
  unfold gateMat flowG
  show embed2 G.1 ((G.2 : Matrix _ _ ℂ) * localRot (pe G.1).1 h) = _
  rw [embed2_mul]
  congr 1
  unfold localRot
  rw [embed2_add, embed2_smul, embed2_smul, embed2_one, embed2_localPauli]
  rfl

lemma step_flow_ne {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) (h : ℝ)
    (m : ℕ) (hm : m ≠ j.val) :
    (if hh : m < T then gateMat (flow pe j h ω ⟨m, hh⟩) else 1) =
      (if hh : m < T then gateMat (ω ⟨m, hh⟩) else 1) := by
  split_ifs with hh
  · have hne : (⟨m, hh⟩ : Fin T) ≠ j := fun e => hm (by rw [← e])
    simp [flow, Function.update_of_ne hne]
  · rfl

lemma circ_shift {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) (h : ℝ) :
    ∀ m : ℕ, prefixProd gateMat (flow pe j h ω) m =
      if m ≤ j.val then prefixProd gateMat ω m
      else ((Real.cos h : ℝ) : ℂ) • prefixProd gateMat ω m +
        (Complex.I * ((Real.sin h : ℝ) : ℂ)) • (prefixProd gateMat ω m * Xgate pe ω j) := by
  intro m
  induction m with
  | zero => simp [prefixProd]
  | succ m ih =>
    simp only [prefixProd]
    by_cases hmj : m + 1 ≤ j.val
    · rw [if_pos hmj, step_flow_ne pe ω j h m (by omega), ih, if_pos (by omega)]
    · rw [if_neg hmj]
      by_cases hm : m = j.val
      · have hjT : m < T := hm ▸ j.2
        rw [ih, if_pos (by omega), dif_pos hjT, dif_pos hjT]
        have hjm : (⟨m, hjT⟩ : Fin T) = j := Fin.ext hm
        rw [hjm]
        simp only [flow, Function.update_self]
        rw [gateMat_flowG]
        set B := prefixProd gateMat ω m with hB
        have hBu : B * Bᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_mem _ m)
        have hX : Xgate pe ω j = Bᴴ * pairPauli pe (ω j).1 * B := by
          simp only [Xgate, gPrefix, hB, hm]
        rw [hX]
        have e : B * (Bᴴ * pairPauli pe (ω j).1 * B) = pairPauli pe (ω j).1 * B := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBu, Matrix.one_mul]
        rw [Matrix.mul_assoc (gateMat (ω j)) B, e]
        simp only [Matrix.mul_assoc, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
          Matrix.mul_smul]
      · rw [step_flow_ne pe ω j h m hm, ih, if_neg (by omega)]
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]

lemma circuitU_flow {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) (h : ℝ) :
    circuitU (flow pe j h ω) = ((Real.cos h : ℝ) : ℂ) • circuitU ω +
      (Complex.I * ((Real.sin h : ℝ) : ℂ)) • (circuitU ω * Xgate pe ω j) := by
  unfold circuitU
  rw [circ_shift pe ω j h T, if_neg (by have := j.2; omega)]

lemma Xgate_flow {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) (h : ℝ) :
    Xgate pe (flow pe j h ω) j = Xgate pe ω j := by
  unfold Xgate gPrefix
  rw [circ_shift pe ω j h j.val, if_pos le_rfl]
  simp [flow, flowG]

lemma pairPauliStr_ne {n : ℕ} (pe : PairPauliChoice n) (e : Pair n) :
    pairPauliStr e (pe e).1 ≠ 0 := by
  intro h
  have := congrFun h e.1.1
  simp [pairPauliStr] at this
  exact (pe e).2.1 this

lemma Xgate_sq {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) :
    Xgate pe ω j * Xgate pe ω j = 1 := by
  unfold Xgate gPrefix
  set B := prefixProd gateMat ω j
  have hBu : B * Bᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_mem _ _)
  have hBu' : Bᴴ * B = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (prefixProd_mem _ _)
  unfold pairPauli
  calc Bᴴ * pauliMat (pairPauliStr (ω j).1 (pe (ω j).1).1) * B *
        (Bᴴ * pauliMat (pairPauliStr (ω j).1 (pe (ω j).1).1) * B)
      = Bᴴ * pauliMat (pairPauliStr (ω j).1 (pe (ω j).1).1) * (B * Bᴴ) *
          pauliMat (pairPauliStr (ω j).1 (pe (ω j).1).1) * B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hBu, Matrix.mul_one, Matrix.mul_assoc (Bᴴ), pauliMat_sq, Matrix.mul_one, hBu']

lemma Xgate_herm {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) :
    (Xgate pe ω j)ᴴ = Xgate pe ω j := by
  unfold Xgate pairPauli
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    pauliMat_herm, Matrix.mul_assoc]

lemma tau_Xgate {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : Fin T) :
    tau (Xgate pe ω j) = 0 := by
  unfold Xgate gPrefix pairPauli
  set B := prefixProd gateMat ω j
  have hBu : B * Bᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (prefixProd_mem _ _)
  rw [tau_mul_comm, ← Matrix.mul_assoc, hBu, Matrix.one_mul]
  simp [tau, pauliMat_trace _ (pairPauliStr_ne pe (ω j).1)]

/-- `f^V = Re τ(V† U_T)`. -/
noncomputable def fV {n T : ℕ} (V : Mat n) (ω : Fin T → Gate n) : ℝ :=
  (tau (Vᴴ * circuitU ω)).re

/-- `W_j^V = ∂_j f^V = Re τ(V† · i U_T X_j)`. -/
noncomputable def WV {n T : ℕ} (pe : PairPauliChoice n) (V : Mat n) (j : Fin T)
    (ω : Fin T → Gate n) : ℝ :=
  (tau (Vᴴ * (Complex.I • (circuitU ω * Xgate pe ω j)))).re

lemma fV_flow {n T : ℕ} (pe : PairPauliChoice n) (V : Mat n) (ω : Fin T → Gate n) (j : Fin T)
    (h : ℝ) : fV V (flow pe j h ω) = Real.cos h * fV V ω + Real.sin h * WV pe V j ω := by
  unfold fV WV
  rw [circuitU_flow]
  set c := Real.cos h
  set s := Real.sin h
  set U := circuitU ω
  set X := Xgate pe ω j
  simp only [Matrix.mul_add, Matrix.mul_smul, tau_add, tau_smul]
  set a := tau (Vᴴ * U)
  set b := tau (Vᴴ * (U * X))
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

lemma WV_flow {n T : ℕ} (pe : PairPauliChoice n) (V : Mat n) (ω : Fin T → Gate n) (j : Fin T)
    (h : ℝ) :
    WV pe V j (flow pe j h ω) = -(Real.sin h * fV V ω) + Real.cos h * WV pe V j ω := by
  unfold fV WV
  rw [Xgate_flow, circuitU_flow]
  set c := Real.cos h
  set s := Real.sin h
  set U := circuitU ω
  set X := Xgate pe ω j
  have hXX : X * X = 1 := Xgate_sq _ _ _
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

end L3
end OneGateComplexity

namespace OneGateComplexity
namespace L3

open L1

instance mat4_secondCountable : SecondCountableTopology (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology ((Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ))

instance u4_secondCountable : SecondCountableTopology U4 :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance oneGateLaw_finite (n : ℕ) : IsFiniteMeasure (oneGateLaw n) := by
  unfold oneGateLaw; infer_instance

lemma haar_map_mul_right (r : U4) :
    Measure.map (· * r) (QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)) =
      QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2) := by
  have hm : Measurable (fun g : U4 => g * r) := measurable_mul_const r
  unfold QAdvFew.PoQOracle.Supplement.haarU
  have h := Measure.haarMeasure_unique
    (Measure.map (· * r) (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U4))) ⊤
  rw [h]
  have h1 : (Measure.map (· * r) (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U4)))
      ((⊤ : TopologicalSpace.PositiveCompacts U4) : Set U4) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ]
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts U4))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at this
  rw [h1, one_smul]

lemma gateMat_cont {n : ℕ} : Continuous (fun G : Gate n => gateMat G) := by
  refine continuous_prod_of_discrete_left.mpr (fun e => ?_)
  unfold gateMat
  refine continuous_pi (fun x => continuous_pi (fun y => ?_))
  simp only [embed2]
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const

lemma prefixG_cont {n T : ℕ} :
    ∀ m : ℕ, Continuous (fun ω : Fin T → Gate n => prefixProd gateMat ω m)
  | 0 => by simp only [prefixProd]; exact continuous_const
  | m + 1 => by
    simp only [prefixProd]
    refine Continuous.mul ?_ (prefixG_cont m)
    by_cases h : m < T
    · simp only [dif_pos h]; exact gateMat_cont.comp (continuous_apply _)
    · simp only [dif_neg h]; exact continuous_const

lemma circuitU_cont {n T : ℕ} : Continuous (fun ω : Fin T → Gate n => circuitU ω) :=
  prefixG_cont T

lemma Xgate_cont {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) :
    Continuous (fun ω : Fin T → Gate n => Xgate pe ω j) := by
  have hp : Continuous (fun ω : Fin T → Gate n => pairPauli pe (ω j).1) :=
    (continuous_of_discreteTopology (f := fun e : Pair n => pairPauli pe e)).comp
      (continuous_fst.comp (continuous_apply j))
  unfold Xgate gPrefix
  exact (((prefixG_cont j).matrix_conjTranspose).mul hp).mul (prefixG_cont j)

lemma tau_cont3 {n : ℕ} : Continuous (fun A : Mat n => tau A) := by
  unfold tau
  exact continuous_const.mul (Continuous.matrix_trace continuous_id)

lemma fV_cont {n T : ℕ} (V : Mat n) : Continuous (fun ω : Fin T → Gate n => fV V ω) := by
  unfold fV
  exact Complex.continuous_re.comp (tau_cont3.comp (continuous_const.mul circuitU_cont))

lemma WV_cont {n T : ℕ} (pe : PairPauliChoice n) (V : Mat n) (j : Fin T) :
    Continuous (fun ω : Fin T → Gate n => WV pe V j ω) := by
  unfold WV
  have h1 : Continuous (fun ω : Fin T → Gate n => circuitU ω * Xgate pe ω j) :=
    circuitU_cont.mul (Xgate_cont pe j)
  exact Complex.continuous_re.comp (tau_cont3.comp (continuous_const.mul
    (h1.const_smul Complex.I)))

lemma flowG_meas {n : ℕ} (pe : PairPauliChoice n) (h : ℝ) :
    Measurable (fun G : Gate n => flowG pe h G) := by
  unfold flowG
  refine measurable_fst.prodMk ?_
  have : Measurable (fun G : Pair n × U4 => G.2 * Rg pe G.1 h) := by
    refine measurable_from_prod_countable_right (fun e => ?_)
    exact measurable_mul_const (Rg pe e h)
  exact this

lemma map_flowG {n : ℕ} (pe : PairPauliChoice n) (h : ℝ) :
    Measure.map (flowG pe h) (oneGateLaw n) = oneGateLaw n := by
  ext S hS
  rw [Measure.map_apply (flowG_meas pe h) hS]
  unfold oneGateLaw
  rw [Measure.prod_apply ((flowG_meas pe h) hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro e
  have : Prod.mk e ⁻¹' (flowG pe h ⁻¹' S) = (· * Rg pe e h) ⁻¹' (Prod.mk e ⁻¹' S) := by
    ext g; simp [flowG]
  rw [this, ← Measure.map_apply (measurable_mul_const _) (measurable_prodMk_left hS),
    haar_map_mul_right]

lemma flow_eq_pi {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (h : ℝ) :
    flow pe j h = fun ω i => (if i = j then flowG pe h else id) (ω i) := by
  funext ω i
  by_cases hij : i = j
  · subst hij; simp [flow]
  · simp [flow, hij]

lemma map_flow {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (h : ℝ) :
    Measure.map (flow pe j h) (circuitLaw n T) = circuitLaw n T := by
  unfold circuitLaw
  rw [flow_eq_pi]
  have hm : ∀ i : Fin T, AEMeasurable (if i = j then flowG pe h else id) (oneGateLaw n) := by
    intro i
    by_cases hij : i = j
    · simp only [hij, if_true]; exact (flowG_meas pe h).aemeasurable
    · simp only [hij, if_false]; exact measurable_id.aemeasurable
  have : ∀ i : Fin T, SigmaFinite (Measure.map (if i = j then flowG pe h else id) (oneGateLaw n)) :=
    fun i => inferInstance
  rw [Measure.pi_map_pi hm]
  congr 1
  funext i
  by_cases hij : i = j
  · simp only [hij, if_true]; exact map_flowG pe h
  · simp only [hij, if_false]; exact Measure.map_id

lemma flow_meas2 {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) :
    Measurable (fun p : ℝ × (Fin T → Gate n) => flow pe j p.1 p.2) := by
  rw [show (fun p : ℝ × (Fin T → Gate n) => flow pe j p.1 p.2) =
      fun p i => (if i = j then flowG pe p.1 (p.2 i) else p.2 i) by
    funext p i
    by_cases hij : i = j
    · subst hij; simp [flow]
    · simp [flow, hij]]
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hij : i = j
  · simp only [hij, if_true]
    unfold flowG
    refine (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk ?_
    -- `(h, ω) ↦ (ω j).2 * Rg pe (ω j).1 h`
    have hF : Measurable (fun q : Pair n × (U4 × ℝ) => q.2.1 * Rg pe q.1 q.2.2) := by
      refine measurable_from_prod_countable_right (fun e => ?_)
      have hc : Continuous (fun q : U4 × ℝ => q.1 * Rg pe e q.2) := by
        refine continuous_fst.mul ?_
        refine Continuous.subtype_mk ?_ _
        unfold localRot
        exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).smul
          continuous_const).add ((continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp continuous_snd))).smul continuous_const)
      exact hc.measurable
    have hg : Measurable (fun p : ℝ × (Fin T → Gate n) => ((p.2 j).1, ((p.2 j).2, p.1))) :=
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
        ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk measurable_fst)
    exact hF.comp hg
  · simp only [hij, if_false]
    exact (measurable_pi_apply i).comp measurable_snd

end L3
end OneGateComplexity

namespace OneGateComplexity
namespace L3A

open MeasureTheory Set Filter Topology

/-- If `F' x = 0` and `φ` is Lipschitz then `φ ∘ F` has derivative `0` at `x`. -/
lemma hasDerivAt_comp_lip_zero (φ F : ℝ → ℝ) (L : ℝ) (hφL : ∀ u v, |φ u - φ v| ≤ L * |u - v|)
    (x : ℝ) (hF : HasDerivAt F 0 x) : HasDerivAt (fun y => φ (F y)) 0 x := by
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  simp only [smul_zero, sub_zero] at hF ⊢
  have hO : (fun y => φ (F y) - φ (F x)) =O[𝓝 x] (fun y => F y - F x) := by
    refine Asymptotics.IsBigO.of_bound L (Eventually.of_forall (fun y => ?_))
    simp only [Real.norm_eq_abs]
    exact hφL _ _
  exact hO.trans_isLittleO hF

/-- The set of points where `F` crosses one of two levels with nonzero slope is countable. -/
lemma crossing_countable (F F' : ℝ → ℝ) (hF : ∀ h, HasDerivAt F (F' h) h) (a b : ℝ) :
    {h : ℝ | (F h = a ∨ F h = b) ∧ F' h ≠ 0}.Countable := by
  set S := {h : ℝ | (F h = a ∨ F h = b) ∧ F' h ≠ 0} with hS
  have hsub : S ⊆ {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} := by
    intro x hx
    refine ⟨hx, ?_⟩
    have ha := (hF x).eventually_ne (c := a) hx.2
    have hb := (hF x).eventually_ne (c := b) hx.2
    have hnot : ∀ᶠ z in 𝓝[≠] x, z ∉ S := by
      filter_upwards [ha, hb] with z hza hzb hz
      rcases hz.1 with h | h
      · exact hza h
      · exact hzb h
    have hle : 𝓝[S ∩ Ioi x] x ≤ 𝓝[≠] x :=
      nhdsWithin_mono _ (fun z hz => ne_of_gt hz.2)
    have h1 : {z | z ∉ S} ∈ 𝓝[S ∩ Ioi x] x := hle hnot
    have h2 : S ∩ Ioi x ∈ 𝓝[S ∩ Ioi x] x := self_mem_nhdsWithin
    rw [← Filter.empty_mem_iff_bot]
    have := Filter.inter_mem h1 h2
    convert this using 1
    ext z
    constructor
    · intro h; exact absurd h (Set.notMem_empty z)
    · rintro ⟨h1, h2⟩; exact absurd h2.1 h1
  exact Set.Countable.mono hsub countable_setOfPred_isolated_right_within

/-- General integration by parts on a period, for a test function with two kinks. -/
lemma ibp_gen (φ ψ : ℝ → ℝ) (a b L C : ℝ) (hφc : Continuous φ)
    (hφd : ∀ x, x ≠ a → x ≠ b → HasDerivAt φ (ψ x) x)
    (hφL : ∀ u v, |φ u - φ v| ≤ L * |u - v|) (hψm : Measurable ψ) (hψb : ∀ x, |ψ x| ≤ C)
    (F F' F'' : ℝ → ℝ) (hF : ∀ h, HasDerivAt F (F' h) h) (hF' : ∀ h, HasDerivAt F' (F'' h) h)
    (hF''c : Continuous F'') (hp0 : F (2 * Real.pi) = F 0) (hp1 : F' (2 * Real.pi) = F' 0) :
    ∫ h in (0 : ℝ)..(2 * Real.pi), (ψ (F h) * F' h ^ 2 + φ (F h) * F'' h) = 0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun h => (hF h).continuousAt)
  have hF'c : Continuous F' := continuous_iff_continuousAt.mpr (fun h => (hF' h).continuousAt)
  set Fn : ℝ → ℝ := fun h => φ (F h) * F' h with hFn
  set S := {h : ℝ | (F h = a ∨ F h = b) ∧ F' h ≠ 0} with hS
  have hSc : S.Countable := crossing_countable F F' hF a b
  have hcont : ContinuousOn Fn (Set.Icc 0 (2 * Real.pi)) :=
    ((hφc.comp hFc).mul hF'c).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 (2 * Real.pi) \ S,
      HasDerivAt Fn (ψ (F x) * F' x ^ 2 + φ (F x) * F'' x) x := by
    intro x hx
    have hxS : x ∉ S := hx.2
    by_cases hlev : F x ≠ a ∧ F x ≠ b
    · have h1 := (hφd (F x) hlev.1 hlev.2).comp x (hF x)
      have h2 := h1.mul (hF' x)
      exact h2.congr_deriv (by simp only [Function.comp_apply]; ring)
    · have hz : F' x = 0 := by
        by_contra hne
        apply hxS
        refine ⟨?_, hne⟩
        by_contra h'
        push_neg at h'
        exact hlev h'
      have h0 : HasDerivAt F 0 x := hz ▸ hF x
      have h1 := hasDerivAt_comp_lip_zero φ F L hφL x h0
      have h2 := h1.mul (hF' x)
      exact h2.congr_deriv (by rw [hz]; ring)
  have hint : IntervalIntegrable (fun x => ψ (F x) * F' x ^ 2 + φ (F x) * F'' x)
      volume 0 (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun x => ψ (F x) * F' x ^ 2) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine Integrable.bdd_mul (c := C) ?_ ?_ ?_
      · exact ((hF'c.pow 2).intervalIntegrable 0 (2 * Real.pi)).1
      · exact (hψm.comp hFc.measurable).aestronglyMeasurable
      · exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hψb _)
    have h2 : IntervalIntegrable (fun x => φ (F x) * F'' x) volume 0 (2 * Real.pi) :=
      ((hφc.comp hFc).mul hF''c).intervalIntegrable 0 (2 * Real.pi)
    exact h1.add h2
  have key := integral_eq_of_hasDerivAt_off_countable_of_le Fn
    (fun x => ψ (F x) * F' x ^ 2 + φ (F x) * F'' x) (by positivity) hSc hcont hderiv hint
  rw [key]
  simp only [hFn, hp0, hp1, sub_self]

end L3A
end OneGateComplexity

namespace OneGateComplexity
namespace L3A

/-- The weight `e^{κ (s − 1/8)²}`. -/
noncomputable def wexp (κ s : ℝ) : ℝ := Real.exp (κ * (s - 1 / 8) ^ 2)

noncomputable def Gw (κ y : ℝ) : ℝ := ∫ s in (1 / 4 : ℝ)..y, wexp κ s

noncomputable def clampAB (x : ℝ) : ℝ := max (1 / 4) (min x (3 / 8))

/-- The test function `φ`, with kinks at `1/4` and `3/8`. -/
noncomputable def phiL (κ x : ℝ) : ℝ := Gw κ (clampAB x)

/-- Its derivative `ψ = e^{κ(x−1/8)²} 1_{(1/4,3/8)}`. -/
noncomputable def psiL (κ x : ℝ) : ℝ := if 1 / 4 < x ∧ x < 3 / 8 then wexp κ x else 0

lemma wexp_cont (κ : ℝ) : Continuous (wexp κ) := by unfold wexp; fun_prop

lemma wexp_pos (κ s : ℝ) : 0 < wexp κ s := Real.exp_pos _

lemma wexp_le (κ : ℝ) (hκ : 0 ≤ κ) {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 3 / 8) :
    wexp κ s ≤ wexp κ (3 / 8) := by
  unfold wexp; apply Real.exp_le_exp.mpr
  have : (s - 1 / 8) ^ 2 ≤ (3 / 8 - 1 / 8) ^ 2 := by nlinarith
  nlinarith

lemma Gw_hasDeriv (κ y : ℝ) : HasDerivAt (Gw κ) (wexp κ y) y :=
  ((wexp_cont κ).integral_hasStrictDerivAt (1 / 4) y).hasDerivAt

lemma Gw_cont (κ : ℝ) : Continuous (Gw κ) :=
  continuous_iff_continuousAt.mpr (fun y => (Gw_hasDeriv κ y).continuousAt)

lemma Gw_base (κ : ℝ) : Gw κ (1 / 4) = 0 := by simp [Gw]

lemma Gw_nonneg (κ : ℝ) {y : ℝ} (hy : 1 / 4 ≤ y) : 0 ≤ Gw κ y :=
  intervalIntegral.integral_nonneg hy (fun s _ => (wexp_pos κ s).le)

lemma clampAB_cont : Continuous clampAB := by unfold clampAB; fun_prop

lemma clampAB_ge (x : ℝ) : 1 / 4 ≤ clampAB x := le_max_left _ _

lemma clampAB_le (x : ℝ) : clampAB x ≤ 3 / 8 := by
  unfold clampAB; exact max_le (by norm_num) (min_le_right _ _)

lemma phiL_cont (κ : ℝ) : Continuous (phiL κ) := (Gw_cont κ).comp clampAB_cont

lemma phiL_nonneg (κ x : ℝ) : 0 ≤ phiL κ x := Gw_nonneg κ (clampAB_ge x)

lemma phiL_of_le (κ : ℝ) {x : ℝ} (hx : x ≤ 1 / 4) : phiL κ x = 0 := by
  unfold phiL clampAB
  rw [min_eq_left (by linarith), max_eq_left hx, Gw_base]

lemma psiL_nonneg (κ x : ℝ) : 0 ≤ psiL κ x := by
  unfold psiL; split_ifs
  · exact (wexp_pos κ x).le
  · exact le_rfl

lemma phiL_hasDeriv (κ : ℝ) {x : ℝ} (h0 : x ≠ 1 / 4) (h1 : x ≠ 3 / 8) :
    HasDerivAt (phiL κ) (psiL κ x) x := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hev : phiL κ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact phiL_of_le κ (le_of_lt hy)
    have : psiL κ x = 0 := by unfold psiL; rw [if_neg (by intro h; linarith [h.1])]
    rw [this]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hev : phiL κ =ᶠ[nhds x] Gw κ := by
        filter_upwards [Ioo_mem_nhds hpos hlt] with y hy
        unfold phiL clampAB
        rw [min_eq_left hy.2.le, max_eq_right hy.1.le]
      have : psiL κ x = wexp κ x := by unfold psiL; rw [if_pos ⟨hpos, hlt⟩]
      rw [this]
      exact (Gw_hasDeriv κ x).congr_of_eventuallyEq hev
    · have hev : phiL κ =ᶠ[nhds x] fun _ => Gw κ (3 / 8) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        unfold phiL clampAB
        rw [min_eq_right (le_of_lt hy), max_eq_right (by norm_num)]
      have : psiL κ x = 0 := by unfold psiL; rw [if_neg (by intro h; linarith [h.2])]
      rw [this]
      exact (hasDerivAt_const x (Gw κ (3 / 8))).congr_of_eventuallyEq hev

lemma psiL_meas (κ : ℝ) : Measurable (psiL κ) := by
  have : psiL κ = Set.indicator (Set.Ioo (1 / 4) (3 / 8)) (wexp κ) := by
    funext x; unfold psiL; simp [Set.indicator, Set.mem_Ioo]
  rw [this]
  exact (wexp_cont κ).measurable.indicator measurableSet_Ioo

lemma psiL_le (κ : ℝ) (hκ : 0 ≤ κ) (x : ℝ) : psiL κ x ≤ wexp κ (3 / 8) := by
  unfold psiL
  split_ifs with h
  · exact wexp_le κ hκ h.1.le h.2.le
  · exact (wexp_pos κ _).le

lemma psiL_bound (κ : ℝ) (hκ : 0 ≤ κ) (x : ℝ) : |psiL κ x| ≤ wexp κ (3 / 8) := by
  rw [abs_of_nonneg (psiL_nonneg κ x)]; exact psiL_le κ hκ x

lemma clampAB_lip (x y : ℝ) : |clampAB x - clampAB y| ≤ |x - y| := by
  unfold clampAB
  have h1 := abs_max_sub_max_le_max (1 / 4 : ℝ) (min x (3 / 8)) (1 / 4) (min y (3 / 8))
  have h2 := abs_min_sub_min_le_max x (3 / 8 : ℝ) y (3 / 8)
  have e1 : max |(1 / 4 : ℝ) - 1 / 4| |min x (3 / 8) - min y (3 / 8)| =
      |min x (3 / 8) - min y (3 / 8)| := by
    rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  have e2 : max |x - y| |(3 / 8 : ℝ) - 3 / 8| = |x - y| := by
    rw [sub_self, abs_zero]; exact max_eq_left (abs_nonneg _)
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2

lemma phiL_lip (κ : ℝ) (hκ : 0 ≤ κ) (x y : ℝ) :
    |phiL κ x - phiL κ y| ≤ wexp κ (3 / 8) * |x - y| := by
  unfold phiL Gw
  rw [intervalIntegral.integral_interval_sub_left]
  · have hb : ∀ s ∈ Set.uIoc (clampAB y) (clampAB x), ‖wexp κ s‖ ≤ wexp κ (3 / 8) := by
      intro s hs
      rw [Real.norm_eq_abs, abs_of_pos (wexp_pos κ s)]
      have hs' := Set.uIoc_subset_uIcc hs
      rw [Set.mem_uIcc] at hs'
      apply wexp_le κ hκ
      · rcases hs' with h | h
        · exact (clampAB_ge y).trans h.1
        · exact (clampAB_ge x).trans h.1
      · rcases hs' with h | h
        · exact h.2.trans (clampAB_le x)
        · exact h.2.trans (clampAB_le y)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at this
    calc _ ≤ wexp κ (3 / 8) * |clampAB x - clampAB y| := this
      _ ≤ wexp κ (3 / 8) * |x - y| :=
          mul_le_mul_of_nonneg_left (clampAB_lip x y) (wexp_pos κ _).le
  · exact (wexp_cont κ).intervalIntegrable _ _
  · exact (wexp_cont κ).intervalIntegrable _ _

/-- `∫_{1/4}^y 2κ(s − 1/8) e^{κ(s−1/8)²} ds = w(y) − w(1/4)`. -/
lemma integral_key (κ y : ℝ) :
    ∫ s in (1 / 4 : ℝ)..y, 2 * κ * (s - 1 / 8) * wexp κ s = wexp κ y - wexp κ (1 / 4) := by
  have hd : ∀ s ∈ Set.uIcc (1 / 4 : ℝ) y,
      HasDerivAt (fun s => wexp κ s) (2 * κ * (s - 1 / 8) * wexp κ s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => κ * (s - 1 / 8) ^ 2) (κ * (2 * (s - 1 / 8))) s := by
      have := ((hasDerivAt_id s).sub_const (1 / 8 : ℝ)).pow 2
      have := this.const_mul κ
      simpa using this
    have h2 := h1.exp
    show HasDerivAt (fun s => Real.exp (κ * (s - 1 / 8) ^ 2))
      (2 * κ * (s - 1 / 8) * Real.exp (κ * (s - 1 / 8) ^ 2)) s
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  exact (((continuous_const.mul (continuous_id.sub continuous_const)).mul
    (wexp_cont κ))).intervalIntegrable _ _

lemma phiL_lower (κ : ℝ) (hκ : 0 ≤ κ) {x : ℝ} (hx : 1 / 4 ≤ x) :
    wexp κ (clampAB x) - wexp κ (1 / 4) ≤ 2 * κ * (x - 1 / 8) * phiL κ x := by
  unfold phiL Gw
  rw [← integral_key κ (clampAB x), ← intervalIntegral.integral_const_mul]
  have hcx : clampAB x ≤ x := by
    unfold clampAB; exact max_le hx (min_le_left _ _)
  apply intervalIntegral.integral_mono_on (clampAB_ge x)
  · exact (((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (wexp_cont κ))).intervalIntegrable _ _
  · exact (continuous_const.mul (wexp_cont κ)).intervalIntegrable _ _
  · intro s hs
    have hw := wexp_pos κ s
    have : 2 * κ * (s - 1 / 8) ≤ 2 * κ * (x - 1 / 8) := by nlinarith [hs.2]
    nlinarith

lemma phiL_le_top (κ x : ℝ) : phiL κ x ≤ Gw κ (3 / 8) := by
  unfold phiL Gw
  have h := intervalIntegral.integral_interval_sub_left (μ := volume)
    ((wexp_cont κ).intervalIntegrable (1 / 4 : ℝ) (3 / 8))
    ((wexp_cont κ).intervalIntegrable (1 / 4 : ℝ) (clampAB x))
  have h2 : 0 ≤ ∫ s in (clampAB x)..(3 / 8 : ℝ), wexp κ s :=
    intervalIntegral.integral_nonneg (clampAB_le x) (fun s _ => (wexp_pos κ s).le)
  linarith

lemma phiL_upper (κ : ℝ) (hκ : 0 ≤ κ) (x : ℝ) :
    κ / 4 * phiL κ x ≤ wexp κ (3 / 8) - wexp κ (1 / 4) := by
  have h1 := phiL_le_top κ x
  have h2 : κ / 4 * Gw κ (3 / 8) ≤ wexp κ (3 / 8) - wexp κ (1 / 4) := by
    unfold Gw
    rw [← integral_key κ (3 / 8), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (continuous_const.mul (wexp_cont κ)).intervalIntegrable _ _
    · exact (((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (wexp_cont κ))).intervalIntegrable _ _
    · intro s hs
      have hw := wexp_pos κ s
      have : κ / 4 ≤ 2 * κ * (s - 1 / 8) := by nlinarith [hs.1]
      nlinarith
  calc κ / 4 * phiL κ x ≤ κ / 4 * Gw κ (3 / 8) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h2

end L3A
end OneGateComplexity

namespace OneGateComplexity
namespace L3A

/-- The pointwise inequality behind Lemma 3 (with `κ = k/(2B)`, `β = κ/4`). -/
lemma pw_core (κ k B : ℝ) (hB : 0 < B) (hk : 0 < k) (hκ : κ = k / (2 * B))
    (F fbar K Γ R : ℝ) (hF : F ≤ fbar) (hK : 0 ≤ K) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ B) (hR : R ≤ B) :
    wexp κ (3 / 8) * (if 3 / 8 ≤ F then (1 : ℝ) else 0) +
        (psiL κ F * Γ + phiL κ F * (-(K * fbar) + κ / 4 * R)) / B ≤
      wexp κ (1 / 4) + 2 * wexp κ (3 / 8) * (if K < k then (1 : ℝ) else 0) := by
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set Ψ := psiL κ F with hΨ
  set Φ := phiL κ F with hΦ
  have hΨ0 : 0 ≤ Ψ := psiL_nonneg κ F
  have hΦ0 : 0 ≤ Φ := phiL_nonneg κ F
  have hwa := wexp_pos κ (1 / 4)
  have hwb := wexp_pos κ (3 / 8)
  have hΦF : 0 ≤ Φ * F := by
    rcases le_or_gt F (1 / 4) with h | h
    · rw [hΦ, phiL_of_le κ h, zero_mul]
    · exact mul_nonneg hΦ0 (by linarith)
  -- step 1: bound the `Y`-part
  have h1 : (Ψ * Γ + Φ * (-(K * fbar) + κ / 4 * R)) / B ≤
      Ψ - K / B * (Φ * F) + κ / 4 * Φ := by
    rw [div_le_iff₀ hB]
    have e1 : Ψ * Γ ≤ Ψ * B := mul_le_mul_of_nonneg_left hΓ hΨ0
    have e2 : Φ * (-(K * fbar)) ≤ Φ * (-(K * F)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hΦ0
    have e3 : Φ * (κ / 4 * R) ≤ Φ * (κ / 4 * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hΦ0
    have e4 : (Ψ - K / B * (Φ * F) + κ / 4 * Φ) * B = Ψ * B - K * (Φ * F) + Φ * (κ / 4 * B) := by
      field_simp
    rw [e4]
    nlinarith
  by_cases hKk : K < k
  · rw [if_pos hKk]
    have hdrop : K / B * (Φ * F) ≥ 0 := mul_nonneg (div_nonneg hK hB.le) hΦF
    have hup := phiL_upper κ hκ0 F
    have hΨb : wexp κ (3 / 8) * (if 3 / 8 ≤ F then (1 : ℝ) else 0) + Ψ ≤ wexp κ (3 / 8) := by
      split_ifs with hF8
      · have : Ψ = 0 := by rw [hΨ]; unfold psiL; rw [if_neg (by intro h; linarith [h.2])]
        rw [this]; linarith
      · have := psiL_le κ hκ0 F; linarith
    linarith
  · rw [if_neg hKk]
    push_neg at hKk
    have hKB : k / B * (Φ * F) ≤ K / B * (Φ * F) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKk hB.le) hΦF
    have hkB : k / B = 2 * κ := by rw [hκ]; field_simp
    rw [hkB] at hKB
    have h2 : (Ψ * Γ + Φ * (-(K * fbar) + κ / 4 * R)) / B ≤
        Ψ - 2 * κ * (Φ * F) + κ / 4 * Φ := by linarith
    have key : wexp κ (3 / 8) * (if 3 / 8 ≤ F then (1 : ℝ) else 0) + Ψ - 2 * κ * (Φ * F) +
        κ / 4 * Φ ≤ wexp κ (1 / 4) := by
      rcases le_or_gt F (1 / 4) with hF4 | hF4
      · have hΦz : Φ = 0 := by rw [hΦ]; exact phiL_of_le κ hF4
        have hΨz : Ψ = 0 := by rw [hΨ]; unfold psiL; rw [if_neg (by intro h; linarith [h.1])]
        rw [if_neg (by linarith), hΦz, hΨz]
        linarith
      · have hlow := phiL_lower κ hκ0 hF4.le
        have e : 2 * κ * (F - 1 / 8) * Φ = 2 * κ * (Φ * F) - κ / 4 * Φ := by ring
        by_cases hF8 : 3 / 8 ≤ F
        · rw [if_pos hF8]
          have hcl : clampAB F = 3 / 8 := by
            unfold clampAB; rw [min_eq_right hF8, max_eq_right (by norm_num)]
          have hΨz : Ψ = 0 := by rw [hΨ]; unfold psiL; rw [if_neg (by intro h; linarith [h.2])]
          rw [hcl] at hlow
          rw [hΨz]
          linarith
        · rw [if_neg hF8]
          push_neg at hF8
          have hcl : clampAB F = F := by
            unfold clampAB; rw [min_eq_left hF8.le, max_eq_right hF4.le]
          have hΨe : Ψ = wexp κ F := by rw [hΨ]; unfold psiL; rw [if_pos ⟨hF4, hF8⟩]
          rw [hcl] at hlow
          rw [hΨe]
          linarith
    linarith

end L3A
end OneGateComplexity

namespace OneGateComplexity
namespace L3B

open MeasureTheory Set Filter Topology

variable {ι : Type*}

/-- Partition function `Z = Σ_{i∈S} e^{β x_i}`. -/
noncomputable def Zs (β : ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ S, Real.exp (β * x i)

/-- Normalized log-sum-exp `f_β = β⁻¹ log(Z/|S|)`. -/
noncomputable def LSE (β : ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ :=
  1 / β * Real.log (Zs β S x / S.card)

/-- `Σ_i p_i y_i` with the Gibbs weights `p_i = e^{β x_i}/Z`. -/
noncomputable def Dv (β : ℝ) (S : Finset ι) (x y : ι → ℝ) : ℝ :=
  (∑ i ∈ S, Real.exp (β * x i) * y i) / Zs β S x

/-- `Σ_i p_i (β y_i² − x_i) − β (Σ_i p_i y_i)²`. -/
noncomputable def Qv (β : ℝ) (S : Finset ι) (x y : ι → ℝ) : ℝ :=
  (∑ i ∈ S, Real.exp (β * x i) * (β * y i ^ 2 - x i)) / Zs β S x - β * Dv β S x y ^ 2

lemma Zs_pos (β : ℝ) {S : Finset ι} (hS : S.Nonempty) (x : ι → ℝ) : 0 < Zs β S x :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) hS

/-- Orbit coordinates `x_i(h) = f_i cos h + W_i sin h`. -/
noncomputable def xo (f W : ι → ℝ) (h : ℝ) : ι → ℝ := fun i => f i * Real.cos h + W i * Real.sin h

/-- Their derivatives `y_i(h) = −f_i sin h + W_i cos h`. -/
noncomputable def yo (f W : ι → ℝ) (h : ℝ) : ι → ℝ := fun i => -(f i * Real.sin h) + W i * Real.cos h

lemma xo_deriv (f W : ι → ℝ) (i : ι) (h : ℝ) :
    HasDerivAt (fun h => xo f W h i) (yo f W h i) h := by
  unfold xo yo
  have := ((Real.hasDerivAt_cos h).const_mul (f i)).add ((Real.hasDerivAt_sin h).const_mul (W i))
  exact this.congr_deriv (by ring)

lemma yo_deriv (f W : ι → ℝ) (i : ι) (h : ℝ) :
    HasDerivAt (fun h => yo f W h i) (-(xo f W h i)) h := by
  unfold xo yo
  have := ((Real.hasDerivAt_sin h).const_mul (f i)).neg.add ((Real.hasDerivAt_cos h).const_mul (W i))
  exact this.congr_deriv (by ring)

lemma exp_deriv (β : ℝ) (f W : ι → ℝ) (i : ι) (h : ℝ) :
    HasDerivAt (fun h => Real.exp (β * xo f W h i))
      (Real.exp (β * xo f W h i) * (β * yo f W h i)) h :=
  ((xo_deriv f W i h).const_mul β).exp

lemma Zs_deriv (β : ℝ) (S : Finset ι) (f W : ι → ℝ) (h : ℝ) :
    HasDerivAt (fun h => Zs β S (xo f W h))
      (∑ i ∈ S, Real.exp (β * xo f W h i) * (β * yo f W h i)) h := by
  unfold Zs
  exact HasDerivAt.fun_sum (u := S) (A := fun i h => Real.exp (β * xo f W h i))
    (fun i _ => exp_deriv β f W i h)

lemma LSE_deriv (β : ℝ) (hβ : β ≠ 0) {S : Finset ι} (hS : S.Nonempty) (f W : ι → ℝ) (h : ℝ) :
    HasDerivAt (fun h => LSE β S (xo f W h)) (Dv β S (xo f W h) (yo f W h)) h := by
  have hZ := Zs_pos β hS (xo f W h)
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 := ((Zs_deriv β S f W h).div_const (S.card : ℝ)).log (by positivity)
  have h2 := h1.const_mul (1 / β)
  unfold LSE Dv
  refine h2.congr_deriv ?_
  have e : ∑ i ∈ S, Real.exp (β * xo f W h i) * (β * yo f W h i) =
      β * ∑ i ∈ S, Real.exp (β * xo f W h i) * yo f W h i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e]
  field_simp

lemma Num_deriv (β : ℝ) (S : Finset ι) (f W : ι → ℝ) (h : ℝ) :
    HasDerivAt (fun h => ∑ i ∈ S, Real.exp (β * xo f W h i) * yo f W h i)
      (∑ i ∈ S, Real.exp (β * xo f W h i) * (β * yo f W h i ^ 2 - xo f W h i)) h := by
  refine HasDerivAt.fun_sum (u := S) (A := fun i h => Real.exp (β * xo f W h i) * yo f W h i)
    (fun i _ => ?_)
  have := (exp_deriv β f W i h).mul (yo_deriv f W i h)
  exact this.congr_deriv (by ring)

lemma Dv_deriv (β : ℝ) {S : Finset ι} (hS : S.Nonempty) (f W : ι → ℝ) (h : ℝ) :
    HasDerivAt (fun h => Dv β S (xo f W h) (yo f W h)) (Qv β S (xo f W h) (yo f W h)) h := by
  have hZ := Zs_pos β hS (xo f W h)
  have h1 := (Num_deriv β S f W h).div (Zs_deriv β S f W h) hZ.ne'
  unfold Dv Qv Dv
  refine h1.congr_deriv ?_
  have e : ∑ i ∈ S, Real.exp (β * xo f W h i) * (β * yo f W h i) =
      β * ∑ i ∈ S, Real.exp (β * xo f W h i) * yo f W h i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e]
  field_simp

lemma Qv_cont (β : ℝ) {S : Finset ι} (hS : S.Nonempty) (f W : ι → ℝ) :
    Continuous (fun h => Qv β S (xo f W h) (yo f W h)) := by
  have hxc : ∀ i, Continuous (fun h => xo f W h i) := fun i => by unfold xo; fun_prop
  have hyc : ∀ i, Continuous (fun h => yo f W h i) := fun i => by unfold yo; fun_prop
  have hZc : Continuous (fun h => Zs β S (xo f W h)) := by
    unfold Zs
    exact continuous_finsetSum _ (fun i _ => Real.continuous_exp.comp (continuous_const.mul (hxc i)))
  have hZ0 : ∀ h, Zs β S (xo f W h) ≠ 0 := fun h => (Zs_pos β hS _).ne'
  have hNc : Continuous (fun h => ∑ i ∈ S, Real.exp (β * xo f W h i) * yo f W h i) :=
    continuous_finsetSum _ (fun i _ =>
      (Real.continuous_exp.comp (continuous_const.mul (hxc i))).mul (hyc i))
  have hMc : Continuous (fun h => ∑ i ∈ S, Real.exp (β * xo f W h i) *
      (β * yo f W h i ^ 2 - xo f W h i)) :=
    continuous_finsetSum _ (fun i _ =>
      (Real.continuous_exp.comp (continuous_const.mul (hxc i))).mul
        ((continuous_const.mul ((hyc i).pow 2)).sub (hxc i)))
  unfold Qv Dv
  exact (hMc.div hZc hZ0).sub (continuous_const.mul ((hNc.div hZc hZ0).pow 2))

lemma xo_periodic (f W : ι → ℝ) : xo f W (2 * Real.pi) = xo f W 0 := by
  funext i; simp [xo, Real.cos_two_pi, Real.sin_two_pi]

lemma yo_periodic (f W : ι → ℝ) : yo f W (2 * Real.pi) = yo f W 0 := by
  funext i; simp [yo, Real.cos_two_pi, Real.sin_two_pi]

lemma xo_zero (f W : ι → ℝ) : xo f W 0 = f := by funext i; simp [xo]

lemma yo_zero (f W : ι → ℝ) : yo f W 0 = W := by funext i; simp [yo]

/-! Pointwise facts. -/

/-- Entropy bound: the Gibbs average dominates the log-sum-exp. -/
lemma LSE_le_avg (β : ℝ) (hβ : 0 < β) {S : Finset ι} (hS : S.Nonempty) (x : ι → ℝ) :
    LSE β S x ≤ (∑ i ∈ S, Real.exp (β * x i) * x i) / Zs β S x := by
  set Z := Zs β S x with hZdef
  have hZ : 0 < Z := Zs_pos β hS x
  set N : ℝ := (S.card : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast hS.card_pos
  -- `Σ p_i log(N p_i) ≥ 0`
  have key : ∀ i ∈ S, Real.exp (β * x i) / Z * (1 - (N * (Real.exp (β * x i) / Z))⁻¹) ≤
      Real.exp (β * x i) / Z * (β * x i - Real.log (Z / N)) := by
    intro i _
    have hp : 0 < Real.exp (β * x i) / Z := div_pos (Real.exp_pos _) hZ
    have hl : Real.log (N * (Real.exp (β * x i) / Z)) = β * x i - Real.log (Z / N) := by
      rw [Real.log_mul hN.ne' hp.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp,
        Real.log_div hZ.ne' hN.ne']
      ring
    rw [← hl]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp.le
  have hsum := Finset.sum_le_sum key
  have hL : ∑ i ∈ S, Real.exp (β * x i) / Z * (1 - (N * (Real.exp (β * x i) / Z))⁻¹) = 0 := by
    have : ∀ i ∈ S, Real.exp (β * x i) / Z * (1 - (N * (Real.exp (β * x i) / Z))⁻¹) =
        Real.exp (β * x i) / Z - 1 / N := by
      intro i _
      have hp : 0 < Real.exp (β * x i) / Z := div_pos (Real.exp_pos _) hZ
      field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      nsmul_eq_mul]
    rw [show ∑ i ∈ S, Real.exp (β * x i) = Z from rfl, div_self hZ.ne', ← hNdef]
    field_simp
    ring
  have hR : ∑ i ∈ S, Real.exp (β * x i) / Z * (β * x i - Real.log (Z / N)) =
      β * ((∑ i ∈ S, Real.exp (β * x i) * x i) / Z) - Real.log (Z / N) := by
    have : ∀ i ∈ S, Real.exp (β * x i) / Z * (β * x i - Real.log (Z / N)) =
        β * (Real.exp (β * x i) * x i / Z) - Real.exp (β * x i) / Z * Real.log (Z / N) := by
      intro i _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div, ← Finset.sum_div]
    rw [show ∑ i ∈ S, Real.exp (β * x i) = Z from rfl, div_self hZ.ne', one_mul]
  rw [hL, hR] at hsum
  unfold LSE
  rw [← hZdef, ← hNdef]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hβ]
  linarith

/-- Jensen: `(Σ p_i y_i)² ≤ Σ p_i y_i²`. -/
lemma Dv_sq_le (β : ℝ) {S : Finset ι} (hS : S.Nonempty) (x y : ι → ℝ) :
    Dv β S x y ^ 2 ≤ (∑ i ∈ S, Real.exp (β * x i) * y i ^ 2) / Zs β S x := by
  set Z := Zs β S x with hZdef
  have hZ : 0 < Z := Zs_pos β hS x
  set D := Dv β S x y with hD
  have h0 : 0 ≤ ∑ i ∈ S, Real.exp (β * x i) * (y i - D) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hexp : ∑ i ∈ S, Real.exp (β * x i) * (y i - D) ^ 2 =
      ∑ i ∈ S, Real.exp (β * x i) * y i ^ 2 - 2 * D * ∑ i ∈ S, Real.exp (β * x i) * y i +
        D ^ 2 * Z := by
    rw [hZdef]; unfold Zs
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hDZ : ∑ i ∈ S, Real.exp (β * x i) * y i = D * Z := by
    rw [hD]; unfold Dv; rw [← hZdef]; field_simp
  rw [hexp, hDZ] at h0
  rw [le_div_iff₀ hZ]
  nlinarith

/-- `f_β ≥ x_i − log|S|/β`. -/
lemma LSE_ge (β : ℝ) (hβ : 0 < β) {S : Finset ι} (x : ι → ℝ) {i : ι} (hi : i ∈ S) :
    x i - Real.log S.card / β ≤ LSE β S x := by
  have hS : S.Nonempty := ⟨i, hi⟩
  have hZ := Zs_pos β hS x
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : Real.exp (β * x i) ≤ Zs β S x :=
    Finset.single_le_sum (f := fun j => Real.exp (β * x j)) (fun j _ => (Real.exp_pos _).le) hi
  have h2 : β * x i ≤ Real.log (Zs β S x) := by
    rw [← Real.log_exp (β * x i)]; exact Real.log_le_log (Real.exp_pos _) h1
  unfold LSE
  rw [Real.log_div hZ.ne' hN.ne']
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ]
  have : (x i - Real.log S.card / β) * β = β * x i - Real.log S.card := by field_simp
  rw [this]
  linarith

end L3B
end OneGateComplexity

namespace OneGateComplexity
namespace L3D

open L1 L3 L3A L3B
open MeasureTheory Set Filter Topology

lemma orbit_ibp {ι : Type*} (κ β : ℝ) (hκ : 0 ≤ κ) (hβ : β ≠ 0) {S : Finset ι} (hS : S.Nonempty)
    (f W : ι → ℝ) :
    ∫ h in (0 : ℝ)..(2 * Real.pi),
      (psiL κ (LSE β S (xo f W h)) * Dv β S (xo f W h) (yo f W h) ^ 2 +
        phiL κ (LSE β S (xo f W h)) * Qv β S (xo f W h) (yo f W h)) = 0 := by
  refine ibp_gen (phiL κ) (psiL κ) (1 / 4) (3 / 8) (wexp κ (3 / 8)) (wexp κ (3 / 8)) (phiL_cont κ)
    (fun x h0 h1 => phiL_hasDeriv κ h0 h1) (phiL_lip κ hκ) (psiL_meas κ) (psiL_bound κ hκ)
    (fun h => LSE β S (xo f W h)) (fun h => Dv β S (xo f W h) (yo f W h))
    (fun h => Qv β S (xo f W h) (yo f W h)) (fun h => LSE_deriv β hβ hS f W h)
    (fun h => Dv_deriv β hS f W h) (Qv_cont β hS f W) ?_ ?_
  · simp only [xo_periodic]
  · simp only [xo_periodic, yo_periodic]

instance gate_compact (n : ℕ) : CompactSpace (Gate n) := inferInstance

lemma bound_of_cont {n T : ℕ} (g : (Fin T → Gate n) → ℝ) (hg : Continuous g) :
    ∃ C, ∀ ω, |g ω| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩

/-- Resampling along the flow of gate `j`. -/
lemma resample3 {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T)
    (Y : (Fin T → Gate n) → ℝ) (hYm : Measurable Y) (C : ℝ) (hYb : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω ∂(circuitLaw n T) =
      ∫ ω, (1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), Y (flow pe j h ω))
        ∂(circuitLaw n T) := by
  set μ := circuitLaw n T with hμ
  have hfin : IsFiniteMeasure μ := by rw [hμ]; unfold circuitLaw; infer_instance
  have hflow : ∀ h : ℝ, Measurable (flow pe j h : (Fin T → Gate n) → (Fin T → Gate n)) :=
    fun h => (flow_meas2 pe j).comp (measurable_const.prodMk measurable_id)
  have hinv : ∀ h : ℝ, ∫ ω, Y (flow pe j h ω) ∂μ = ∫ ω, Y ω ∂μ := by
    intro h
    rw [← integral_map (hflow h).aemeasurable hYm.aestronglyMeasurable, hμ, map_flow]
  have hjoint : Measurable (fun p : ℝ × (Fin T → Gate n) => Y (flow pe j p.1 p.2)) :=
    hYm.comp (flow_meas2 pe j)
  have hint : Integrable (Function.uncurry fun (h : ℝ) (ω : Fin T → Gate n) => Y (flow pe j h ω))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μ) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hjoint.aestronglyMeasurable C (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs]
    exact hYb _
  have hswap := integral_integral_swap hint
  have hpi : 0 < 2 * Real.pi := by positivity
  calc ∫ ω, Y ω ∂μ = 1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), ∫ ω, Y ω ∂μ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp
    _ = 1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), ∫ ω, Y (flow pe j h ω) ∂μ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro h _
        exact (hinv h).symm
    _ = 1 / (2 * Real.pi) * ∫ ω, (∫ h in (0 : ℝ)..(2 * Real.pi), Y (flow pe j h ω)) ∂μ := by
        congr 1
        rw [intervalIntegral.integral_of_le hpi.le]
        rw [hswap]
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => (intervalIntegral.integral_of_le hpi.le).symm)
    _ = ∫ ω, (1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), Y (flow pe j h ω)) ∂μ := by
        rw [integral_const_mul]

lemma tau_sub3 {n : ℕ} (A B : Mat n) : tau (A - B) = tau A - tau B := by
  unfold tau; rw [Matrix.trace_sub]; ring

end L3D
end OneGateComplexity

namespace OneGateComplexity
namespace L3D

open L1 L3 L3A L3B
open MeasureTheory Set Filter Topology

noncomputable def fvec {n T : ℕ} (ω : Fin T → Gate n) : UN n → ℝ := fun V => fV (V : Mat n) ω

noncomputable def Wvec {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (ω : Fin T → Gate n) :
    UN n → ℝ := fun V => WV pe (V : Mat n) j ω

/-- The summand `Y_j = a_j (ψ(f_β) (∂_j f_β)² + φ(f_β) ∂_j² f_β)`. -/
noncomputable def Yj {n T : ℕ} (κ β : ℝ) (𝒱 : Finset (UN n)) (pe : PairPauliChoice n)
    (a : Fin T → (Fin T → Gate n) → Bool) (j : Fin T) (ω : Fin T → Gate n) : ℝ :=
  if a j ω then
    psiL κ (LSE β 𝒱 (fvec ω)) * Dv β 𝒱 (fvec ω) (Wvec pe j ω) ^ 2 +
      phiL κ (LSE β 𝒱 (fvec ω)) * Qv β 𝒱 (fvec ω) (Wvec pe j ω)
  else 0

lemma fvec_flow {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (h : ℝ) (ω : Fin T → Gate n) :
    fvec (flow pe j h ω) = xo (fvec ω) (Wvec pe j ω) h := by
  funext V; simp only [fvec, Wvec, xo, fV_flow]; ring

lemma Wvec_flow {n T : ℕ} (pe : PairPauliChoice n) (j : Fin T) (h : ℝ) (ω : Fin T → Gate n) :
    Wvec pe j (flow pe j h ω) = yo (fvec ω) (Wvec pe j ω) h := by
  funext V; simp only [fvec, Wvec, yo, WV_flow]; ring

lemma a_flow {n T : ℕ} (pe : PairPauliChoice n) {β : Type*} (j : Fin T)
    (g : (Fin T → Gate n) → β) (hg : FlowInvariant pe j g) (h : ℝ) (ω : Fin T → Gate n) :
    g (flow pe j h ω) = g ω :=
  hg ω h ((ω j).2 * Rg pe (ω j).1 h) rfl

lemma Zs_cont {n T : ℕ} (β : ℝ) (𝒱 : Finset (UN n)) :
    Continuous (fun ω : Fin T → Gate n => Zs β 𝒱 (fvec ω)) := by
  unfold Zs
  exact continuous_finsetSum _ (fun V _ =>
    Real.continuous_exp.comp (continuous_const.mul (fV_cont (V : Mat n))))

lemma F_cont {n T : ℕ} (β : ℝ) {𝒱 : Finset (UN n)} (h𝒱 : 𝒱.Nonempty) :
    Continuous (fun ω : Fin T → Gate n => LSE β 𝒱 (fvec ω)) := by
  unfold LSE
  refine continuous_const.mul ?_
  refine Continuous.log ((Zs_cont β 𝒱).div_const _) (fun ω => ?_)
  have := Zs_pos β h𝒱 (fvec ω)
  have hN : (0 : ℝ) < 𝒱.card := by exact_mod_cast h𝒱.card_pos
  positivity

lemma Dv_cont2 {n T : ℕ} (β : ℝ) {𝒱 : Finset (UN n)} (h𝒱 : 𝒱.Nonempty) (pe : PairPauliChoice n)
    (j : Fin T) :
    Continuous (fun ω : Fin T → Gate n => Dv β 𝒱 (fvec ω) (Wvec pe j ω)) := by
  unfold Dv
  refine Continuous.div ?_ (Zs_cont β 𝒱) (fun ω => (Zs_pos β h𝒱 _).ne')
  exact continuous_finsetSum _ (fun V _ =>
    (Real.continuous_exp.comp (continuous_const.mul (fV_cont (V : Mat n)))).mul
      (WV_cont pe (V : Mat n) j))

lemma Qv_cont2 {n T : ℕ} (β : ℝ) {𝒱 : Finset (UN n)} (h𝒱 : 𝒱.Nonempty) (pe : PairPauliChoice n)
    (j : Fin T) :
    Continuous (fun ω : Fin T → Gate n => Qv β 𝒱 (fvec ω) (Wvec pe j ω)) := by
  unfold Qv
  refine Continuous.sub (Continuous.div ?_ (Zs_cont β 𝒱) (fun ω => (Zs_pos β h𝒱 _).ne'))
    (continuous_const.mul ((Dv_cont2 β h𝒱 pe j).pow 2))
  exact continuous_finsetSum _ (fun V _ =>
    (Real.continuous_exp.comp (continuous_const.mul (fV_cont (V : Mat n)))).mul
      ((continuous_const.mul ((WV_cont pe (V : Mat n) j).pow 2)).sub (fV_cont (V : Mat n))))

lemma Yj_meas {n T : ℕ} (κ β : ℝ) {𝒱 : Finset (UN n)} (h𝒱 : 𝒱.Nonempty) (pe : PairPauliChoice n)
    (a : Fin T → (Fin T → Gate n) → Bool) (ha : ∀ j, Measurable (a j)) (j : Fin T) :
    Measurable (Yj κ β 𝒱 pe a j) := by
  unfold Yj
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (ha j) (measurableSet_singleton true)
  · exact (((psiL_meas κ).comp (F_cont β h𝒱).measurable).mul
      ((Dv_cont2 β h𝒱 pe j).measurable.pow_const 2)).add
      (((phiL_cont κ).comp (F_cont β h𝒱)).measurable.mul (Qv_cont2 β h𝒱 pe j).measurable)

lemma Yj_bound {n T : ℕ} (κ β : ℝ) (hκ : 0 ≤ κ) {𝒱 : Finset (UN n)} (h𝒱 : 𝒱.Nonempty)
    (pe : PairPauliChoice n) (a : Fin T → (Fin T → Gate n) → Bool) (j : Fin T) :
    ∃ C, ∀ ω, |Yj κ β 𝒱 pe a j ω| ≤ C := by
  obtain ⟨C1, hC1⟩ := bound_of_cont _ (Dv_cont2 (n := n) (T := T) β h𝒱 pe j)
  obtain ⟨C2, hC2⟩ := bound_of_cont _ (Qv_cont2 (n := n) (T := T) β h𝒱 pe j)
  refine ⟨wexp κ (3 / 8) * C1 ^ 2 + Gw κ (3 / 8) * C2, fun ω => ?_⟩
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 ω)
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hC2 ω)
  have hG0 : 0 ≤ Gw κ (3 / 8) := Gw_nonneg κ (by norm_num)
  unfold Yj
  split_ifs
  · have h1 : |psiL κ (LSE β 𝒱 (fvec ω))| ≤ wexp κ (3 / 8) := psiL_bound κ hκ _
    have h2 : |phiL κ (LSE β 𝒱 (fvec ω))| ≤ Gw κ (3 / 8) := by
      rw [abs_of_nonneg (phiL_nonneg κ _)]; exact phiL_le_top κ _
    have h3 : |Dv β 𝒱 (fvec ω) (Wvec pe j ω) ^ 2| ≤ C1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC1 ω) 2
    calc _ ≤ |psiL κ (LSE β 𝒱 (fvec ω)) * Dv β 𝒱 (fvec ω) (Wvec pe j ω) ^ 2| +
          |phiL κ (LSE β 𝒱 (fvec ω)) * Qv β 𝒱 (fvec ω) (Wvec pe j ω)| := abs_add_le _ _
      _ ≤ wexp κ (3 / 8) * C1 ^ 2 + Gw κ (3 / 8) * C2 := by
          rw [abs_mul, abs_mul]
          have e1 := mul_le_mul h1 h3 (abs_nonneg _) (wexp_pos κ _).le
          have e2 := mul_le_mul h2 (hC2 ω) (abs_nonneg _) hG0
          linarith
  · rw [abs_zero]
    have := (wexp_pos κ (3 / 8)).le
    have := mul_nonneg hG0 hC20
    nlinarith [sq_nonneg C1]

lemma EY_zero {n T : ℕ} (κ β : ℝ) (hκ : 0 ≤ κ) (hβ : β ≠ 0) {𝒱 : Finset (UN n)}
    (h𝒱 : 𝒱.Nonempty) (pe : PairPauliChoice n) (a : Fin T → (Fin T → Gate n) → Bool)
    (ha : ∀ j, Measurable (a j)) (ha_flow : ∀ j, FlowInvariant pe j (a j)) (j : Fin T) :
    ∫ ω, Yj κ β 𝒱 pe a j ω ∂(circuitLaw n T) = 0 := by
  obtain ⟨C, hC⟩ := Yj_bound κ β hκ h𝒱 pe a j
  rw [resample3 pe j _ (Yj_meas κ β h𝒱 pe a ha j) C hC]
  have : ∀ ω : Fin T → Gate n,
      (1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), Yj κ β 𝒱 pe a j (flow pe j h ω)) = 0 := by
    intro ω
    have e : ∀ h : ℝ, Yj κ β 𝒱 pe a j (flow pe j h ω) =
        if a j ω then
          psiL κ (LSE β 𝒱 (xo (fvec ω) (Wvec pe j ω) h)) *
              Dv β 𝒱 (xo (fvec ω) (Wvec pe j ω) h) (yo (fvec ω) (Wvec pe j ω) h) ^ 2 +
            phiL κ (LSE β 𝒱 (xo (fvec ω) (Wvec pe j ω) h)) *
              Qv β 𝒱 (xo (fvec ω) (Wvec pe j ω) h) (yo (fvec ω) (Wvec pe j ω) h)
        else 0 := by
      intro h
      unfold Yj
      rw [a_flow pe j (a j) (ha_flow j) h ω, fvec_flow, Wvec_flow]
    simp_rw [e]
    by_cases haj : a j ω = true
    · simp only [haj, if_true]
      rw [orbit_ibp κ β hκ hβ h𝒱, mul_zero]
    · simp only [haj]
      simp
  simp_rw [this]
  simp

end L3D
end OneGateComplexity

namespace OneGateComplexity
namespace L3D

open L1 L3 L3A L3B
open MeasureTheory Set Filter Topology

lemma d2_imp3 {n : ℕ} (U V : Mat n) (hU : U ∈ unitaryGroup (Idx n) ℂ)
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
    rw [e, tau_sub3, tau_add, tau_add, tau_one, Complex.sub_re, Complex.add_re, Complex.add_re, h3]
    simp; ring
  rw [hre] at h
  by_contra hcon
  push_neg at hcon
  have : 1 < Real.sqrt (2 - 2 * (tau (Vᴴ * U)).re) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  linarith

lemma IsmulU_mem3 {n : ℕ} {A : Mat n} (hA : A ∈ unitaryGroup (Idx n) ℂ) :
    Complex.I • A ∈ unitaryGroup (Idx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : Aᴴ * A = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hA
  rw [h1]
  have : star Complex.I * Complex.I = 1 := by simp
  rw [this, one_smul]

lemma selCount_cast3 {T : ℕ} (b : Fin T → Bool) :
    (selCount b : ℝ) = ∑ j, (if b j then (1 : ℝ) else 0) := by
  unfold selCount; push_cast; rfl

lemma WV_eq_tau {n T : ℕ} (pe : PairPauliChoice n) (V : Mat n) (j : Fin T) (ω : Fin T → Gate n) :
    WV pe V j ω = (tau (Xgate pe ω j * (Complex.I • (Vᴴ * circuitU ω)))).re := by
  unfold WV
  rw [Matrix.mul_smul, Matrix.mul_smul, tau_smul, tau_smul, tau_mul_comm (Xgate pe ω j),
    Matrix.mul_assoc]

lemma frame_V {n T : ℕ} (pe : PairPauliChoice n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Gate n) → Bool)
    (hS : ∀ ω : Fin T → Gate n,
      loewnerLE (frameOp (fun j => a j ω) (Xgate pe ω)) (B • (1 : GOp n)))
    (V : UN n) (ω : Fin T → Gate n) :
    ∑ j, (if a j ω then (WV pe (V : Mat n) j ω) ^ 2 else 0) ≤ B := by
  have hM : Complex.I • ((V : Mat n)ᴴ * circuitU ω) ∈ unitaryGroup (Idx n) ℂ := by
    apply IsmulU_mem3
    refine mul_mem ?_ (prefixProd_mem _ _)
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem V.2
  have := frame_bound (Xgate pe ω) (Xgate_herm pe ω) (tau_Xgate pe ω) (fun j => a j ω) B hB.le
    (hS ω) _ hM
  simp_rw [WV_eq_tau]
  exact this

lemma pointwise3 {n T : ℕ} (pe : PairPauliChoice n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Gate n) → Bool)
    (hS : ∀ ω : Fin T → Gate n,
      loewnerLE (frameOp (fun j => a j ω) (Xgate pe ω)) (B • (1 : GOp n)))
    (k : ℝ) (hk : 0 < k) (𝒱 : Finset (UN n)) (h𝒱 : 𝒱.Nonempty) (ω : Fin T → Gate n) :
    wexp (k / (2 * B)) (3 / 8) *
        (if 3 / 8 ≤ LSE (k / (2 * B) / 4) 𝒱 (fvec ω) then (1 : ℝ) else 0) +
      (∑ j, Yj (k / (2 * B)) (k / (2 * B) / 4) 𝒱 pe a j ω) / B ≤
      wexp (k / (2 * B)) (1 / 4) + 2 * wexp (k / (2 * B)) (3 / 8) *
        (if (selCount (fun j => a j ω) : ℝ) < k then (1 : ℝ) else 0) := by
  set κ := k / (2 * B) with hκ
  set β := κ / 4 with hβ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  set x := fvec ω with hx
  set Z := Zs β 𝒱 x with hZ
  have hZpos : 0 < Z := Zs_pos β h𝒱 x
  set F := LSE β 𝒱 x with hF
  set fbar := (∑ V ∈ 𝒱, Real.exp (β * x V) * x V) / Z with hfbar
  set A2 : Fin T → ℝ := fun j => (∑ V ∈ 𝒱, Real.exp (β * x V) * Wvec pe j ω V ^ 2) / Z with hA2
  set D : Fin T → ℝ := fun j => Dv β 𝒱 x (Wvec pe j ω) with hD
  set Γ := ∑ j, (if a j ω then D j ^ 2 else 0) with hΓ
  set R := ∑ j, (if a j ω then A2 j - D j ^ 2 else 0) with hR
  set K := ∑ j, (if a j ω then (1 : ℝ) else 0) with hK
  have hQ : ∀ j, Qv β 𝒱 x (Wvec pe j ω) = β * A2 j - fbar - β * D j ^ 2 := by
    intro j
    simp only [Qv, hA2, hfbar, hD]
    rw [show (∑ V ∈ 𝒱, Real.exp (β * x V) * (β * Wvec pe j ω V ^ 2 - x V)) =
        β * (∑ V ∈ 𝒱, Real.exp (β * x V) * Wvec pe j ω V ^ 2) -
          ∑ V ∈ 𝒱, Real.exp (β * x V) * x V by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro V _; ring]
    rw [← hZ]
    field_simp
  have hDA : ∀ j, D j ^ 2 ≤ A2 j := fun j => Dv_sq_le β h𝒱 x (Wvec pe j ω)
  have hsumA : ∑ j, (if a j ω then A2 j else 0) ≤ B := by
    have e1 : ∀ j, (if a j ω then A2 j else 0) =
        (∑ V ∈ 𝒱, Real.exp (β * x V) * (if a j ω then Wvec pe j ω V ^ 2 else 0)) / Z := by
      intro j; simp only [hA2]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Finset.sum_div, Finset.sum_comm]
    have e2 : ∀ V ∈ 𝒱, ∑ j, Real.exp (β * x V) * (if a j ω then Wvec pe j ω V ^ 2 else 0) ≤
        Real.exp (β * x V) * B := by
      intro V _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (frame_V pe B hB a hS V ω) (Real.exp_pos _).le
    have e3 := Finset.sum_le_sum e2
    rw [← Finset.sum_mul] at e3
    rw [div_le_iff₀ hZpos]
    calc _ ≤ (∑ V ∈ 𝒱, Real.exp (β * x V)) * B := e3
      _ = B * Z := by rw [hZ]; unfold Zs; ring
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hΓB : Γ ≤ B := by
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hsumA
    split_ifs
    · exact hDA j
    · exact le_rfl
  have hRB : R ≤ B := by
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hsumA
    split_ifs
    · linarith [sq_nonneg (D j)]
    · exact le_rfl
  have hFf : F ≤ fbar := LSE_le_avg β hβ0 h𝒱 x
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have hKsel : (selCount (fun j => a j ω) : ℝ) = K := selCount_cast3 _
  have hper : ∀ j, Yj κ β 𝒱 pe a j ω =
      psiL κ F * (if a j ω then D j ^ 2 else 0) +
        phiL κ F * (-((if a j ω then (1 : ℝ) else 0) * fbar) +
          κ / 4 * (if a j ω then A2 j - D j ^ 2 else 0)) := by
    intro j
    unfold Yj
    split_ifs
    · rw [hQ j]; simp only [hD, hF, hx, hβ]; ring
    · ring
  have hY : ∑ j, Yj κ β 𝒱 pe a j ω = psiL κ F * Γ + phiL κ F * (-(K * fbar) + κ / 4 * R) := by
    rw [Finset.sum_congr rfl (fun j _ => hper j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hKsel, hY]
  exact pw_core κ k B hB hk hκ F fbar K Γ R hFf hK0 hΓ0 hΓB hRB

end L3D
end OneGateComplexity

namespace OneGateComplexity
namespace L3D

open L1 L3 L3A L3B
open MeasureTheory Set Filter Topology

lemma int_ite_one3 {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → Prop)
    [DecidablePred p] (hp : MeasurableSet {θ | p θ}) :
    ∫ θ, (if p θ then (1 : ℝ) else 0) ∂μ = μ.real {θ | p θ} := by
  have : (fun θ => if p θ then (1 : ℝ) else 0) = Set.indicator {θ | p θ} 1 := by
    funext θ; simp [Set.indicator]
  rw [this, integral_indicator_one hp]

lemma circuitLaw_univ_le (n T : ℕ) : (circuitLaw n T) Set.univ ≤ 1 := by
  unfold circuitLaw
  rw [Measure.pi_univ]
  apply Finset.prod_le_one'
  intro i _
  unfold oneGateLaw
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  have hh : (QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)) Set.univ = 1 := measure_univ
  rw [hh, mul_one]
  by_cases h : (Set.univ : Set (Pair n)).Nonempty
  · rw [ProbabilityTheory.uniformOn_of_univ Set.finite_univ h]
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, ProbabilityTheory.uniformOn_empty_meas]
    simp

theorem lemma3_main (n T : ℕ) (pe : PairPauliChoice n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Gate n) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_flow : ∀ j, FlowInvariant pe j (a j))
    (hS : ∀ ω : Fin T → Gate n,
      loewnerLE (frameOp (fun j => a j ω) (Xgate pe ω)) (B • (1 : GOp n)))
    (k : ℝ) (hk : 0 < k) (𝒱 : Finset (UN n)) (h𝒱 : 𝒱.Nonempty)
    (hlog : Real.log (𝒱.card : ℝ) ≤ k / (64 * B)) :
    (circuitLaw n T).real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
      2 * (circuitLaw n T).real {ω | (selCount (fun j => a j ω) : ℝ) < k} +
        Real.exp (-k / (64 * B)) := by
  classical
  set κ := k / (2 * B) with hκ
  set β := κ / 4 with hβ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  set μ := circuitLaw n T with hμ
  have hfin : IsFiniteMeasure μ := by rw [hμ]; unfold circuitLaw; infer_instance
  have hμ1 : μ.real Set.univ ≤ 1 := by
    have := circuitLaw_univ_le n T
    rw [← hμ] at this
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  set wa := wexp κ (1 / 4) with hwa
  set wb := wexp κ (3 / 8) with hwb
  have hwa0 : 0 < wa := wexp_pos _ _
  have hwb0 : 0 < wb := wexp_pos _ _
  set E1 := {ω : Fin T → Gate n | 3 / 8 ≤ LSE β 𝒱 (fvec ω)} with hE1
  set E2 := {ω : Fin T → Gate n | (selCount (fun j => a j ω) : ℝ) < k} with hE2
  have hE1m : MeasurableSet E1 :=
    measurableSet_le measurable_const (F_cont β h𝒱).measurable
  have hselm : Measurable (fun ω : Fin T → Gate n => (selCount (fun j => a j ω) : ℝ)) := by
    have : (fun ω : Fin T → Gate n => (selCount (fun j => a j ω) : ℝ)) =
        fun ω => ∑ j, (if a j ω then (1 : ℝ) else 0) := by
      funext ω; exact selCount_cast3 _
    rw [this]
    exact Finset.measurable_sum _ (fun j _ =>
      Measurable.ite ((ha_meas j) (measurableSet_singleton true)) measurable_const
        measurable_const)
  have hE2m : MeasurableSet E2 := measurableSet_lt hselm measurable_const
  -- integrability
  have hYint : ∀ j, Integrable (Yj κ β 𝒱 pe a j) μ := by
    intro j
    obtain ⟨C, hC⟩ := Yj_bound κ β hκ0.le h𝒱 pe a j
    exact Integrable.of_bound (Yj_meas κ β h𝒱 pe a ha_meas j).aestronglyMeasurable C
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hC ω))
  have hI1 : Integrable (fun ω => if 3 / 8 ≤ LSE β 𝒱 (fvec ω) then (1 : ℝ) else 0) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ (fun ω => ?_))
    · exact (Measurable.ite hE1m measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hI2 : Integrable (fun ω => if (selCount (fun j => a j ω) : ℝ) < k then (1 : ℝ) else 0) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ (fun ω => ?_))
    · exact (Measurable.ite hE2m measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hsumI : Integrable (fun ω => (∑ j, Yj κ β 𝒱 pe a j ω) / B) μ :=
    (integrable_finsetSum _ (fun j _ => hYint j)).div_const B
  have hint1 : Integrable (fun ω => wb * (if 3 / 8 ≤ LSE β 𝒱 (fvec ω) then (1 : ℝ) else 0) +
      (∑ j, Yj κ β 𝒱 pe a j ω) / B) μ := (hI1.const_mul wb).add hsumI
  have hint2 : Integrable (fun ω => wa + 2 * wb *
      (if (selCount (fun j => a j ω) : ℝ) < k then (1 : ℝ) else 0)) μ :=
    (integrable_const wa).add (hI2.const_mul (2 * wb))
  have hmono : ∫ ω, (wb * (if 3 / 8 ≤ LSE β 𝒱 (fvec ω) then (1 : ℝ) else 0) +
      (∑ j, Yj κ β 𝒱 pe a j ω) / B) ∂μ ≤ ∫ ω, (wa + 2 * wb *
      (if (selCount (fun j => a j ω) : ℝ) < k then (1 : ℝ) else 0)) ∂μ :=
    integral_mono hint1 hint2 (fun ω => pointwise3 pe B hB a hS k hk 𝒱 h𝒱 ω)
  rw [integral_add (hI1.const_mul wb) hsumI, integral_add (integrable_const wa)
    (hI2.const_mul (2 * wb)), integral_const_mul, integral_const_mul, integral_div,
    integral_finset_sum _ (fun j _ => hYint j), integral_const, int_ite_one3 μ _ hE1m,
    int_ite_one3 μ _ hE2m] at hmono
  have hzero : ∑ j, ∫ ω, Yj κ β 𝒱 pe a j ω ∂μ = 0 :=
    Finset.sum_eq_zero (fun j _ => EY_zero κ β hκ0.le hβ0.ne' h𝒱 pe a ha_meas ha_flow j)
  rw [hzero, zero_div, add_zero, smul_eq_mul] at hmono
  -- `μ(E1) ≤ wa/wb + 2 μ(E2)`
  have hE1b : μ.real E1 ≤ wa / wb + 2 * μ.real E2 := by
    have h1 : wb * μ.real E1 ≤ wa + 2 * wb * μ.real E2 := by
      have : μ.real Set.univ * wa ≤ wa := by nlinarith
      linarith
    rw [div_add' _ _ _ hwb0.ne', le_div_iff₀ hwb0]
    linarith
  have hratio : wa / wb ≤ Real.exp (-k / (64 * B)) := by
    rw [hwa, hwb]
    unfold wexp
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [hκ]
    have : (k / (2 * B) * (1 / 4 - 1 / 8) ^ 2 - k / (2 * B) * (3 / 8 - 1 / 8) ^ 2) =
        -(3 * k / (128 * B)) := by field_simp; ring
    rw [this]
    have : -k / (64 * B) = -(2 * k / (128 * B)) := by field_simp; ring
    rw [this]
    have : 2 * k / (128 * B) ≤ 3 * k / (128 * B) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- event inclusion
  have hsub : {ω : Fin T → Gate n | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ⊆ E1 := by
    rintro ω ⟨V, hV, hd⟩
    have h1 := d2_imp3 (circuitU ω) (V : Mat n) (prefixProd_mem ω T) V.2 hd
    have h2 := LSE_ge β hβ0 (fvec ω) hV
    have h3 : Real.log (𝒱.card : ℝ) / β ≤ 1 / 8 := by
      rw [div_le_iff₀ hβ0]
      have : k / (64 * B) = 1 / 8 * β := by rw [hβ, hκ]; field_simp; ring
      linarith
    show 3 / 8 ≤ LSE β 𝒱 (fvec ω)
    have : fvec ω V = (tau ((V : Mat n)ᴴ * circuitU ω)).re := rfl
    linarith
  calc μ.real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤ μ.real E1 :=
        measureReal_mono hsub
    _ ≤ wa / wb + 2 * μ.real E2 := hE1b
    _ ≤ Real.exp (-k / (64 * B)) + 2 * μ.real E2 := by linarith
    _ = 2 * μ.real E2 + Real.exp (-k / (64 * B)) := by ring

end L3D
end OneGateComplexity

open OneGateComplexity

/-- Lemma 3 (arXiv:2609.17457v1, p. 11). -/
theorem solution (n T : ℕ) (pe : PairPauliChoice n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Gate n) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_flow : ∀ j, FlowInvariant pe j (a j))
    (hS : ∀ ω : Fin T → Gate n,
      loewnerLE (frameOp (fun j => a j ω) (Xgate pe ω)) (B • (1 : GOp n)))
    (k : ℝ) (hk : 0 < k) (𝒱 : Finset (UN n)) (h𝒱 : 𝒱.Nonempty)
    (hlog : Real.log (𝒱.card : ℝ) ≤ k / (64 * B)) :
    (circuitLaw n T).real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
      2 * (circuitLaw n T).real {ω | (selCount (fun j => a j ω) : ℝ) < k} +
        Real.exp (-k / (64 * B)) :=
  L3D.lemma3_main n T pe B hB a ha_meas ha_flow hS k hk 𝒱 h𝒱 hlog
