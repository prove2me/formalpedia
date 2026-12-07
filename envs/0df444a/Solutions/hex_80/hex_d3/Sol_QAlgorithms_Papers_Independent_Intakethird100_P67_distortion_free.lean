-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.distortion_free
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:36:11.606686+00:00
-- url     : https://prove2.me/submissions/221399b4-15b8-4841-9a24-0fd8736b363d

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67

theorem df_kron_mul_apply {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U : Matrix I I ℂ) (M : Matrix (I × B) (I × B) ℂ) (x y : I × B) :
    (Matrix.kronecker U (1 : Matrix B B ℂ) * M) x y = ∑ k, U x.1 k * M (k, x.2) y := by
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

theorem df_mul_kron_conj_apply {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U : Matrix I I ℂ) (M : Matrix (I × B) (I × B) ℂ) (x y : I × B) :
    (M * (Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ) x y = ∑ k, M x (k, y.2) * star (U y.1 k) := by
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    apply_ite (starRingEnd ℂ)]

theorem df_onAncilla_conj {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ} (U : Matrix I I ℂ)
    (V : Matrix (I × Bool) (I × Bool) ℂ) (j : Fin T) :
    onAncilla (Matrix.kronecker U (1 : Matrix Bool Bool ℂ) * V *
        (Matrix.kronecker U (1 : Matrix Bool Bool ℂ))ᴴ) j =
      Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ) * onAncilla V j *
        (Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ))ᴴ := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [df_mul_kron_conj_apply]
  simp only [df_kron_mul_apply]
  simp only [onAncilla, df_mul_kron_conj_apply, df_kron_mul_apply]
  split_ifs with h
  · rfl
  · simp

theorem df_kron_conj_conj {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) :
    (Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ * Matrix.kronecker U (1 : Matrix B B ℂ) = 1 := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem df_kron_conj_conj' {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) :
    Matrix.kronecker U (1 : Matrix B B ℂ) * (Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ = 1 := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem df_foldl_conj {X : Type*} [Fintype X] [DecidableEq X] (E : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (Gs : List (Matrix X X ℂ)) (V0 : Matrix X X ℂ) :
    (Gs.map fun G => E * G * Eᴴ).foldl (fun V G => G * V) (E * V0 * Eᴴ) =
      E * Gs.foldl (fun V G => G * V) V0 * Eᴴ := by
  induction Gs generalizing V0 with
  | nil => rfl
  | cons G Gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]

theorem df_history_conj {I L : Type*} [Fintype I] [DecidableEq I] {T : ℕ} (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (W : L → Matrix (I × Bool) (I × Bool) ℂ) (h : Fin T → L) :
    historyUnitary (transportedGate U W) h =
      Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ) * historyUnitary W h *
        (Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ))ᴴ := by
  unfold historyUnitary
  have hl : (List.ofFn fun j : Fin T => onAncilla (transportedGate U W (h j)) j) =
      (List.ofFn fun j : Fin T => onAncilla (W (h j)) j).map fun G =>
        Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ) * G *
          (Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ))ᴴ := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact df_onAncilla_conj U (W (h j)) j
  rw [hl, ← df_foldl_conj _ (df_kron_conj_conj U hU), Matrix.mul_one, df_kron_conj_conj' U hU']

theorem df_pureDensity_act {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (phi : EuclideanSpace ℂ I) :
    pureDensity (act U phi) = U * pureDensity phi * Uᴴ := by
  ext a b
  simp [pureDensity, act, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.conjTranspose_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem df_traceRight_conj {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U : Matrix I I ℂ) (Z : Matrix (I × B) (I × B) ℂ) :
    traceRight (Matrix.kronecker U (1 : Matrix B B ℂ) * Z * (Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ) =
      U * traceRight Z * Uᴴ := by
  ext a b
  simp only [traceRight, Matrix.of_apply, df_mul_kron_conj_apply]
  simp only [df_kron_mul_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]

theorem df_kron_conj_left {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (U P : Matrix I I ℂ) (Y : Matrix B B ℂ) :
    Matrix.kronecker (U * P * Uᴴ) Y =
      Matrix.kronecker U (1 : Matrix B B ℂ) * Matrix.kronecker P Y *
        (Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem df_branch_conj {I L : Type*} [Fintype I] [DecidableEq I] {T : ℕ} (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (W : L → Matrix (I × Bool) (I × Bool) ℂ)
    (phi : EuclideanSpace ℂ I) (h : Fin T → L) (b : Bool) (rho : Matrix I I ℂ) :
    jointBranchHistory W (transportedGate U W) phi (act U phi) h b rho =
      Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ) * jointBranchHistory W W phi phi h b rho *
        (Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ))ᴴ := by
  have hE := df_kron_conj_conj (B := Qubits T) U hU
  simp only [jointBranchHistory]
  rw [df_history_conj U hU hU', df_pureDensity_act, df_kron_conj_left]
  generalize Matrix.kronecker U (1 : Matrix (Qubits T) (Qubits T) ℂ) = E at hE ⊢
  simp only [densityConjugation, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]

universe u_1 u_3 in
theorem solution {I : Type u_1} {K : Type u_3} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (phi : K → EuclideanSpace ℂ I) (a : K) (hK : 2 ≤ Fintype.card K)
    (hphi : ∀ k, IsState (phi k)) (hgen : Generates (pureSamples phi)) (T : ℕ) :
    ∀ U : Matrix.unitaryGroup I ℂ, ∀ rho : Matrix I I ℂ, IsDensityMatrix rho →
      emulate phi a (U : Matrix I I ℂ) T rho = densityConjugation (U : Matrix I I ℂ) (emulate phi a 1 T rho) := by
  intro U rho _
  have hU : (U : Matrix I I ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU' : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have h1 : emulate phi a 1 T rho = traceRight (jointEmulator (nonanchorProbability a)
      (erasureGate phi a) (erasureGate phi a) (phi a) (phi a) T rho) := by
    have ht : transportedGate (1 : Matrix I I ℂ) (erasureGate phi a) = erasureGate phi a := by
      funext l
      simp only [transportedGate, densityConjugation, Matrix.kronecker, Matrix.one_kronecker_one,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hp : act (1 : Matrix I I ℂ) (phi a) = phi a := by simp [act]
    rw [emulate, ht, hp]
  have h2 : jointEmulator (nonanchorProbability a) (erasureGate phi a)
      (transportedGate (U : Matrix I I ℂ) (erasureGate phi a)) (phi a) (act (U : Matrix I I ℂ) (phi a)) T rho =
      Matrix.kronecker (U : Matrix I I ℂ) (1 : Matrix (Qubits T) (Qubits T) ℂ) *
        jointEmulator (nonanchorProbability a) (erasureGate phi a) (erasureGate phi a) (phi a) (phi a) T rho *
        (Matrix.kronecker (U : Matrix I I ℂ) (1 : Matrix (Qubits T) (Qubits T) ℂ))ᴴ := by
    simp only [jointEmulator, jointBranch, df_branch_conj _ hU hU', Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [emulate, h2, df_traceRight_conj, h1]
  rfl
