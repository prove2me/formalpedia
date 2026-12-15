-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P18.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:16:38.561611+00:00
-- url     : https://prove2.me/submissions/ecf1570d-411e-438c-90ad-f00373f85d1a

import Definitions.hex_f4.hex_10.Def_QAlgorithms_Papers_Independent_Advance50_P18

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18
open scoped ComplexConjugate

lemma psum {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → R) :
    ∏ j, ∑ b, f j b = ∑ x : Fin n → Bool, ∏ j, f j (x j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]


lemma one_qubit (c s : ℝ) (h : c^2 + s^2 = 1) (b d : Bool) :
    ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      ((1/2 : ℂ) * ((if x then Stabilizer.Pauli.Y else Stabilizer.Pauli.I).mat b y *
        ((if y then (s:ℂ) else c) * conj (if z then (s:ℂ) else c)) *
        conj ((if x then Stabilizer.Pauli.Y else Stabilizer.Pauli.I).mat d z)))
    = if b = d then 1/2 else 0 := by
  have h' : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast h
  cases b <;> cases d <;>
    simp [Stabilizer.Pauli.mat, pauliY, Complex.conj_ofReal] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> first | ring1 | linear_combination (1/2 : ℂ) * h'

noncomputable def gM (x : Bool) : Stabilizer.Pauli := if x then Stabilizer.Pauli.Y else Stabilizer.Pauli.I

noncomputable def amp (t : ℝ) (y : Bool) : ℂ := if y then (Real.sin t : ℂ) else (Real.cos t : ℂ)

lemma key {n : ℕ} (θ : Fin n → ℝ) (b d : Fin n → Bool) :
    encrypt (realPauli n) (pureDensity (realProductVector θ)) b d =
    ∏ j, ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      ((1/2 : ℂ) * ((gM x).mat (b j) y * (amp (θ j) y * conj (amp (θ j) z)) *
        conj ((gM x).mat (d j) z))) := by
  simp_rw [psum]
  simp only [encrypt, realPauli, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, pureDensity, realProductVector, Stabilizer.PauliString.toMatrix,
    Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_prod, smul_eq_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  simp [gM, amp]

lemma one_qubit' (t : ℝ) (b d : Bool) :
    ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      ((1/2 : ℂ) * ((gM x).mat b y * (amp t y * conj (amp t z)) *
        conj ((gM x).mat d z))) = if b = d then 1/2 else 0 :=
  one_qubit (Real.cos t) (Real.sin t) (by rw [add_comm]; exact Real.sin_sq_add_cos_sq t) b d

lemma enc_eq {n : ℕ} (θ : Fin n → ℝ) :
    encrypt (realPauli n) (pureDensity (realProductVector θ)) = sourceMixedIdentity (Qubits n) := by
  ext b d
  rw [key]
  simp only [one_qubit']
  rw [Finset.prod_ite_zero]
  simp only [sourceMixedIdentity, Matrix.smul_apply, Matrix.one_apply, Finset.mem_univ,
    true_implies, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_bool, Fintype.card_pi, Finset.prod_const]
  by_cases h : b = d
  · subst h; simp
  · have : ¬ ∀ i, b i = d i := fun h' => h (funext h')
    simp [this, h]

lemma unit_Y {n : ℕ} (x : Fin n → Bool) :
    (realPauli n).U x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext b d
  have h1 : ∀ (u v w : Bool), ∑ y : Bool, star ((gM u).mat y v) * (gM u).mat y w =
      if v = w then 1 else 0 := by
    intro u v w
    cases u <;> cases v <;> cases w <;> simp [gM, Stabilizer.Pauli.mat, pauliY]
  have h2 : (star ((realPauli n).U x) * (realPauli n).U x) b d =
      ∏ j, ∑ y : Bool, star ((gM (x j)).mat y (b j)) * (gM (x j)).mat y (d j) := by
    rw [psum]
    simp only [realPauli, Matrix.mul_apply, Matrix.star_apply, Stabilizer.PauliString.toMatrix,
      Matrix.of_apply, star_mul', star_prod, Finset.prod_mul_distrib, gM]
    simp
  rw [h2]
  simp only [h1]
  rw [Finset.prod_ite_zero]
  simp only [Matrix.one_apply, Finset.mem_univ, true_implies, Finset.prod_const_one]
  by_cases h : b = d
  · subst h; simp
  · have : ¬ ∀ i, b i = d i := fun h' => h (funext h')
    simp [this, h]

lemma state_real {n : ℕ} (θ : Fin n → ℝ) : IsState (realProductVector θ) := by
  unfold IsState
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have : ∀ b : Fin n → Bool, ‖realProductVector θ b‖ ^ 2 = ∏ j, (‖amp (θ j) (b j)‖ ^ 2) := by
    intro b
    simp [realProductVector, amp, norm_prod, Finset.prod_pow]
  simp only [this]
  rw [← psum (R := ℝ) (fun j y => ‖amp (θ j) y‖ ^ 2)]
  apply Finset.prod_eq_one
  intro j _
  simp only [amp, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_add_cos_sq _

open scoped ComplexOrder in
lemma smi_density (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    IsDensityMatrix (sourceMixedIdentity I) := by
  refine ⟨?_, ?_⟩
  · unfold sourceMixedIdentity
    apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    have : ((Fintype.card I : ℂ)⁻¹) = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  · unfold sourceMixedIdentity
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem solution (n : ℕ) :
    BarePQC (realProductSource n) (realPauli n) (sourceMixedIdentity (Qubits n)) := by
  refine ⟨⟨?_, ?_, unit_Y⟩, smi_density _, ?_⟩
  · intro k; simp [realPauli]
  · simp [realPauli]
  · rintro psi ⟨θ, -, rfl⟩
    exact ⟨state_real θ, enc_eq θ⟩
