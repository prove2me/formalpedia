-- Prove2me | solution 1 for LogNegMonotone.ref39_basic_operations
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:20:56.994283+00:00
-- url     : https://prove2.me/submissions/5a41c590-e89d-499f-aa7e-5ba3be4167ed

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section
namespace LogNegMonotone
open QAlgorithms

lemma cfc_cont {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  exact (Matrix.finite_real_spectrum (A := H)).continuousOn f

lemma sq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Hᴴ * H = cfc (fun x : ℝ => |x|^2) H := by
  rw [hH.eq]
  have h1 : cfc (fun x : ℝ => x * x) H = cfc (fun x : ℝ => x) H * cfc (fun x : ℝ => x) H :=
    cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) H (cfc_cont _ _) (cfc_cont _ _)
  rw [cfc_id' ℝ H] at h1
  rw [← h1]
  exact (cfc_congr (fun x _ => by simp [sq_abs, sq])).symm

lemma traceNorm_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    traceNorm H = (cfc (fun x : ℝ => max x 0) H).trace.re
      + (cfc (fun x : ℝ => max (-x) 0) H).trace.re := by
  unfold traceNorm
  rw [sq_cfc hH]
  have h2 : cfc Real.sqrt (cfc (fun x : ℝ => |x|^2) H) = cfc (fun x : ℝ => |x|) H := by
    rw [← cfc_comp Real.sqrt (fun x : ℝ => |x|^2) H hH.isSelfAdjoint
      ((Matrix.finite_real_spectrum (A := H)).image _ |>.continuousOn _) (cfc_cont _ _)]
    exact cfc_congr (fun x _ => by simp [Function.comp, Real.sqrt_sq_eq_abs])
  rw [h2]
  have h3 : cfc (fun x : ℝ => |x|) H = cfc (fun x : ℝ => max x 0) H + cfc (fun x : ℝ => max (-x) 0) H := by
    rw [← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
    refine cfc_congr (fun x _ => ?_)
    rcases le_total 0 x with h | h
    · simp [abs_of_nonneg h, h]
    · simp [abs_of_nonpos h, h]
  rw [h3, Matrix.trace_add]; simp



lemma trace_mul_psd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have : (star C * C * Q).trace = (C * Q * Cᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]; simp [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [this]
  have h := (hQ.mul_mul_conjTranspose_same C).trace_nonneg
  exact (Complex.nonneg_iff.1 h).1

lemma cfc_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (cfc f H).PosSemidef := by
  have : 0 ≤ cfc f H := cfc_nonneg (fun x _ => hf x)
  exact Matrix.nonneg_iff_posSemidef.1 this

lemma traceNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    traceNorm (P - Q) ≤ P.trace.re + Q.trace.re := by
  have hH : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  set H := P - Q with hHdef
  rw [traceNorm_herm hH]
  set E1 := cfc (fun x : ℝ => if 0 < x then (1:ℝ) else 0) H with hE1
  set E1' := cfc (fun x : ℝ => if 0 < x then (0:ℝ) else 1) H with hE1'
  set E2 := cfc (fun x : ℝ => if x < 0 then (1:ℝ) else 0) H with hE2
  set E2' := cfc (fun x : ℝ => if x < 0 then (0:ℝ) else 1) H with hE2'
  have s1 : E1 + E1' = 1 := by
    rw [hE1, hE1', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h])
  have s2 : E2 + E2' = 1 := by
    rw [hE2, hE2', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : x < 0 <;> simp [h])
  have p1 : E1.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p1' : E1'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p2 : E2.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have p2' : E2'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have hp : cfc (fun x : ℝ => max x 0) H = E1 * H := by
    have : cfc (fun x : ℝ => (if 0 < x then (1:ℝ) else 0) * x) H = E1 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if 0 < x then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    rw [← this]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h, le_of_lt, not_lt.1])
  have hm : cfc (fun x : ℝ => max (-x) 0) H = -(E2 * H) := by
    have : cfc (fun x : ℝ => (if x < 0 then (1:ℝ) else 0) * x) H = E2 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if x < 0 then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    have h2 : cfc (fun x : ℝ => -((if x < 0 then (1:ℝ) else 0) * x)) H = -(E2 * H) := by
      rw [cfc_neg (a := H), this]
    rw [← h2]
    exact cfc_congr (fun x _ => by
      by_cases h : x < 0
      · simp [h, le_of_lt]
      · simp [h]; exact not_lt.1 h)
  rw [hp, hm]
  have a1 := trace_mul_psd_nonneg p1 hP
  have a2 := trace_mul_psd_nonneg p1 hQ
  have a3 := trace_mul_psd_nonneg p1' hP
  have a4 := trace_mul_psd_nonneg p2 hP
  have a5 := trace_mul_psd_nonneg p2 hQ
  have a6 := trace_mul_psd_nonneg p2' hQ
  have t1 : (E1 * P).trace.re + (E1' * P).trace.re = P.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, s1, Matrix.one_mul]
  have t2 : (E2 * Q).trace.re + (E2' * Q).trace.re = Q.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, s2, Matrix.one_mul]
  have e1 : (E1 * H).trace.re = (E1 * P).trace.re - (E1 * Q).trace.re := by
    rw [hHdef, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have e2 : (-(E2 * H)).trace.re = (E2 * Q).trace.re - (E2 * P).trace.re := by
    rw [hHdef, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub, Complex.neg_re, Complex.sub_re]; ring
  rw [e1, e2]
  linarith



lemma matAbs_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    matAbs H = cfc (fun x : ℝ => max x 0) H + cfc (fun x : ℝ => max (-x) 0) H := by
  unfold matAbs
  rw [sq_cfc hH]
  have h2 : cfc Real.sqrt (cfc (fun x : ℝ => |x|^2) H) = cfc (fun x : ℝ => |x|) H := by
    rw [← cfc_comp Real.sqrt (fun x : ℝ => |x|^2) H hH.isSelfAdjoint
      ((Matrix.finite_real_spectrum (A := H)).image _ |>.continuousOn _) (cfc_cont _ _)]
    exact cfc_congr (fun x _ => by simp [Function.comp, Real.sqrt_sq_eq_abs])
  rw [h2, ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
  refine cfc_congr (fun x _ => ?_)
  rcases le_total 0 x with h | h
  · simp [abs_of_nonneg h, h]
  · simp [abs_of_nonpos h, h]

lemma herm_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    H = cfc (fun x : ℝ => max x 0) H - cfc (fun x : ℝ => max (-x) 0) H := by
  rw [← cfc_sub (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
  conv_lhs => rw [← cfc_id' ℝ H]
  exact cfc_congr (fun x _ => by
    rcases le_total 0 x with h | h
    · simp [h]
    · simp [h])

theorem eq_7_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΨ : IsPositiveMap Ψ)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm (Ψ X) ≤ (Ψ (matAbs X)).trace.re := by
  have hp := cfc_psd X (fun x : ℝ => max x 0) (fun x => le_max_right _ _)
  have hm := cfc_psd X (fun x : ℝ => max (-x) 0) (fun x => le_max_right _ _)
  have h1 : Ψ X = Ψ (cfc (fun x : ℝ => max x 0) X) - Ψ (cfc (fun x : ℝ => max (-x) 0) X) := by
    rw [← map_sub, ← herm_decomp hX]
  rw [h1, matAbs_herm hX, map_add, Matrix.trace_add, Complex.add_re]
  exact traceNorm_sub_le (hΨ _ hp) (hΨ _ hm)

lemma duality_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (h1 : (1 - U).PosSemidef) (h2 : (1 + U).PosSemidef) :
    (H * U).trace.re ≤ traceNorm H := by
  rw [traceNorm_herm hH]
  have hp := cfc_psd H (fun x : ℝ => max x 0) (fun x => le_max_right _ _)
  have hm := cfc_psd H (fun x : ℝ => max (-x) 0) (fun x => le_max_right _ _)
  have a1 := trace_mul_psd_nonneg hp h1
  have a2 := trace_mul_psd_nonneg hm h2
  have hd := herm_decomp hH
  have e : (H * U).trace.re = (cfc (fun x : ℝ => max x 0) H * U).trace.re
      - (cfc (fun x : ℝ => max (-x) 0) H * U).trace.re := by
    conv_lhs => rw [hd]
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [e]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.add_re] at a1 a2
  linarith

lemma duality_exists {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    ∃ U : Matrix ι ι ℂ, U.IsHermitian ∧ (1 - U).PosSemidef ∧ (1 + U).PosSemidef ∧
      (H * U).trace.re = traceNorm H := by
  set E1 := cfc (fun x : ℝ => if 0 < x then (1:ℝ) else 0) H with hE1
  set E1' := cfc (fun x : ℝ => if 0 < x then (0:ℝ) else 1) H with hE1'
  set E2 := cfc (fun x : ℝ => if x < 0 then (1:ℝ) else 0) H with hE2
  set E2' := cfc (fun x : ℝ => if x < 0 then (0:ℝ) else 1) H with hE2'
  have s1 : E1 + E1' = 1 := by
    rw [hE1, hE1', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h])
  have s2 : E2 + E2' = 1 := by
    rw [hE2, hE2', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : x < 0 <;> simp [h])
  have p1 : E1.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p1' : E1'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p2 : E2.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have p2' : E2'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have hp : cfc (fun x : ℝ => max x 0) H = E1 * H := by
    have : cfc (fun x : ℝ => (if 0 < x then (1:ℝ) else 0) * x) H = E1 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if 0 < x then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    rw [← this]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h, le_of_lt, not_lt.1])
  have hm : cfc (fun x : ℝ => max (-x) 0) H = -(E2 * H) := by
    have : cfc (fun x : ℝ => (if x < 0 then (1:ℝ) else 0) * x) H = E2 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if x < 0 then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    have h2 : cfc (fun x : ℝ => -((if x < 0 then (1:ℝ) else 0) * x)) H = -(E2 * H) := by
      rw [cfc_neg (a := H), this]
    rw [← h2]
    exact cfc_congr (fun x _ => by
      by_cases h : x < 0
      · simp [h, le_of_lt]
      · simp [h]; exact not_lt.1 h)
  refine ⟨E1 - E2, ?_, ?_, ?_, ?_⟩
  · exact p1.isHermitian.sub p2.isHermitian
  · have : 1 - (E1 - E2) = E1' + E2 := by
      rw [← s1]; abel
    rw [this]; exact p1'.add p2
  · have : 1 + (E1 - E2) = E1 + E2' := by
      rw [← s2]; abel
    rw [this]; exact p1.add p2'
  · rw [traceNorm_herm hH, hp, hm]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_neg, Complex.neg_re]
    rw [Matrix.trace_mul_comm H E1, Matrix.trace_mul_comm H E2]
    ring


lemma ptf_trace {A B : Type*} [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ) :
    (QAlgorithms.Entanglement.partialTransposeFirst X).trace = X.trace := by
  simp [Matrix.trace, QAlgorithms.Entanglement.partialTransposeFirst]

lemma ptf_herm {A B : Type*} {X : Matrix (A × B) (A × B) ℂ} (hX : X.IsHermitian) :
    (QAlgorithms.Entanglement.partialTransposeFirst X).IsHermitian := by
  ext p q
  have := congrFun (congrFun hX.eq (p.1, q.2)) (q.1, p.2)
  simp only [Matrix.conjTranspose_apply, QAlgorithms.Entanglement.partialTransposeFirst, Matrix.of_apply] 
  simp only [Matrix.conjTranspose_apply] at this
  rw [← this]; exact star_star _

section Iv
open QAlgorithms QAlgorithms.Entanglement

def trAlin (C A B : Type*) [Fintype C] :
    Matrix ((C × A) × B) ((C × A) × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := traceOutAncillaA
  map_add' X Y := by ext p q; simp [traceOutAncillaA, Finset.sum_add_distrib]
  map_smul' c X := by ext p q; simp [traceOutAncillaA, Finset.mul_sum]

def trBlin (A B C : Type*) [Fintype C] :
    Matrix (A × (B × C)) (A × (B × C)) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := traceOutAncillaB
  map_add' X Y := by ext p q; simp [traceOutAncillaB, Finset.sum_add_distrib]
  map_smul' c X := by ext p q; simp [traceOutAncillaB, Finset.mul_sum]

lemma trA_psd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {X : Matrix ((C × A) × B) ((C × A) × B) ℂ} (hX : X.PosSemidef) :
    (traceOutAncillaA X).PosSemidef := by
  have : traceOutAncillaA X = ∑ c : C, X.submatrix (fun p : A × B => ((c, p.1), p.2))
      (fun p : A × B => ((c, p.1), p.2)) := by
    ext p q; simp [traceOutAncillaA, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun c _ => hX.submatrix _)

lemma trB_psd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {X : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hX : X.PosSemidef) :
    (traceOutAncillaB X).PosSemidef := by
  have : traceOutAncillaB X = ∑ c : C, X.submatrix (fun p : A × B => (p.1, (p.2, c)))
      (fun p : A × B => (p.1, (p.2, c))) := by
    ext p q; simp [traceOutAncillaB, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun c _ => hX.submatrix _)

lemma trA_trace {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : Matrix ((C × A) × B) ((C × A) × B) ℂ) : (traceOutAncillaA X).trace = X.trace := by
  simp [Matrix.trace, traceOutAncillaA, Fintype.sum_prod_type, Finset.sum_comm (γ := C)]

lemma trB_trace {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : Matrix (A × (B × C)) (A × (B × C)) ℂ) : (traceOutAncillaB X).trace = X.trace := by
  simp [Matrix.trace, traceOutAncillaB, Fintype.sum_prod_type, Finset.sum_comm (γ := C)]

lemma iv_A {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ) (hρ : IsDensityMatrix ρ) :
    traceNorm (partialTransposeFirst (traceOutAncillaA ρ)) ≤ traceNorm (partialTransposeFirst ρ) := by
  have hR := ptf_herm hρ.1.isHermitian
  set R := partialTransposeFirst ρ
  have hcomm : partialTransposeFirst (traceOutAncillaA ρ) = traceOutAncillaA R := rfl
  have := eq_7_aux (trAlin C A B) (fun X hX => trA_psd hX) R hR
  have h2 : (trAlin C A B (matAbs R)).trace.re = traceNorm R := by
    show (traceOutAncillaA (matAbs R)).trace.re = _
    rw [trA_trace]; rfl
  rw [hcomm]
  exact h2 ▸ this

lemma iv_B {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : IsDensityMatrix ρ) :
    traceNorm (partialTransposeFirst (traceOutAncillaB ρ)) ≤ traceNorm (partialTransposeFirst ρ) := by
  have hR := ptf_herm hρ.1.isHermitian
  set R := partialTransposeFirst ρ
  have hcomm : partialTransposeFirst (traceOutAncillaB ρ) = traceOutAncillaB R := rfl
  have := eq_7_aux (trBlin A B C) (fun X hX => trB_psd hX) R hR
  have h2 : (trBlin A B C (matAbs R)).trace.re = traceNorm R := by
    show (traceOutAncillaB (matAbs R)).trace.re = _
    rw [trB_trace]; rfl
  rw [hcomm]
  exact h2 ▸ this

end Iv

section Ii
open QAlgorithms QAlgorithms.Entanglement

lemma kronL_apply {A A' B : Type*} [Fintype A] [Fintype A'] [Fintype B] [DecidableEq B]
    (K : Matrix A' A ℂ) (Y : Matrix (A × B) (A × B) ℂ) (a1 a2 : A') (b1 b2 : B) :
    ((K ⊗ₖ (1 : Matrix B B ℂ)) * Y * (K ⊗ₖ (1 : Matrix B B ℂ))ᴴ) (a1, b1) (a2, b2) =
      ∑ a, ∑ a', K a1 a * Y (a, b1) (a', b2) * star (K a2 a') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]


lemma kronR_apply {A B B' : Type*} [Fintype B] [Fintype B'] [Fintype A] [DecidableEq A]
    (K : Matrix B' B ℂ) (Y : Matrix (A × B) (A × B) ℂ) (a1 a2 : A) (b1 b2 : B') :
    (((1 : Matrix A A ℂ) ⊗ₖ K) * Y * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ) (a1, b1) (a2, b2) =
      ∑ b, ∑ b', K b1 b * Y (a1, b) (a2, b') * star (K b2 b') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [Finset.sum_mul]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single a2 (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_true]
  exact Finset.sum_comm


lemma ptf_kronL {A A' B : Type*} [Fintype A] [Fintype A'] [Fintype B] [DecidableEq B]
    (K : Matrix A' A ℂ) (Y : Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst ((K ⊗ₖ (1 : Matrix B B ℂ)) * Y * (K ⊗ₖ (1 : Matrix B B ℂ))ᴴ) =
      (K.map star ⊗ₖ (1 : Matrix B B ℂ)) * partialTransposeFirst Y *
        (K.map star ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTransposeFirst, Matrix.of_apply]
  rw [kronL_apply, kronL_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  simp [Matrix.map_apply]
  ring

lemma ptf_kronR {A B B' : Type*} [Fintype B] [Fintype B'] [Fintype A] [DecidableEq A]
    (K : Matrix B' B ℂ) (Y : Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ K) * Y * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ) =
      ((1 : Matrix A A ℂ) ⊗ₖ K) * partialTransposeFirst Y * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTransposeFirst, Matrix.of_apply]
  rw [kronR_apply, kronR_apply]
  simp only [Matrix.of_apply]

lemma ii_A {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTransposeFirst ((U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ)).charpoly =
      (partialTransposeFirst ρ).charpoly := by
  rw [ptf_kronL]
  set W := U.map star ⊗ₖ (1 : Matrix B B ℂ) with hW
  have hWW : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h1 : (U.map star)ᴴ * U.map star = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 hU
      have h2 := congrArg Matrix.transpose this
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
      convert h2 using 2
      · ext i j; simp [Matrix.conjTranspose_apply]
      · ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1]; simp
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc _ Wᴴ W, hWW,
    Matrix.mul_one]

lemma ii_B {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : Matrix B B ℂ) (hV : V ∈ Matrix.unitaryGroup B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ V) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ)).charpoly =
      (partialTransposeFirst ρ).charpoly := by
  rw [ptf_kronR]
  set W := (1 : Matrix A A ℂ) ⊗ₖ V with hW
  have hWW : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
    rw [h1]; simp
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc _ Wᴴ W, hWW,
    Matrix.mul_one]

end Ii

section Iso

lemma iso_proj_psd {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (T : Matrix ιX ιY ℂ) (hT : Tᴴ * T = 1) : (1 - T * Tᴴ).PosSemidef := by
  have h : (1 - T * Tᴴ) = (1 - T * Tᴴ)ᴴ * (1 - T * Tᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, hT, Matrix.one_mul]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma iso_traceNorm {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (T : Matrix ιX ιY ℂ) (hT : Tᴴ * T = 1) (Q : Matrix ιY ιY ℂ) (hQ : Q.IsHermitian) :
    traceNorm (T * Q * Tᴴ) = traceNorm Q := by
  have hN : (T * Q * Tᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.eq,
      Matrix.mul_assoc]
  apply le_antisymm
  · obtain ⟨U, _, h1, h2, heq⟩ := duality_exists hN
    rw [← heq]
    have e : (T * Q * Tᴴ * U).trace = (Q * (Tᴴ * U * T)).trace := by
      rw [show T * Q * Tᴴ * U = T * (Q * Tᴴ * U) by simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [e]
    refine duality_le hQ ?_ ?_
    · have : 1 - Tᴴ * U * T = Tᴴ * (1 - U) * T := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hT]
      rw [this]; exact h1.conjTranspose_mul_mul_same T
    · have : 1 + Tᴴ * U * T = Tᴴ * (1 + U) * T := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hT]
      rw [this]; exact h2.conjTranspose_mul_mul_same T
  · obtain ⟨U, _, h1, h2, heq⟩ := duality_exists hQ
    rw [← heq]
    have e : (T * Q * Tᴴ * (T * U * Tᴴ)).trace = (Q * U).trace := by
      have : T * Q * Tᴴ * (T * U * Tᴴ) = T * (Q * U) * Tᴴ := by
        calc T * Q * Tᴴ * (T * U * Tᴴ) = T * Q * (Tᴴ * T) * U * Tᴴ := by simp only [Matrix.mul_assoc]
          _ = T * (Q * U) * Tᴴ := by rw [hT]; simp [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul, Matrix.trace_mul_comm]
    rw [← e]
    refine duality_le hN ?_ ?_
    · have : 1 - T * U * Tᴴ = (1 - T * Tᴴ) + T * (1 - U) * Tᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        abel
      rw [this]; exact (iso_proj_psd T hT).add (h1.mul_mul_conjTranspose_same T)
    · have : 1 + T * U * Tᴴ = (1 - T * Tᴴ) + T * (1 + U) * Tᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        abel
      rw [this]; exact (iso_proj_psd T hT).add (h2.mul_mul_conjTranspose_same T)

lemma iso_charpoly {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (T : Matrix ιX ιY ℂ) (hT : Tᴴ * T = 1) (Q : Matrix ιY ιY ℂ)
    (hle : Fintype.card ιY ≤ Fintype.card ιX) :
    (T * Q * Tᴴ).charpoly = Polynomial.X ^ (Fintype.card ιX - Fintype.card ιY) * Q.charpoly := by
  rw [Matrix.charpoly_mul_comm_of_le (T * Q) Tᴴ hle, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul]

end Iso

section I
open QAlgorithms QAlgorithms.Entanglement

def TA {C : Type*} (A B : Type*) [DecidableEq A] [DecidableEq B] (φ : C → ℂ) :
    Matrix ((C × A) × B) (A × B) ℂ :=
  Matrix.of fun p q => star (φ p.1.1) * (if (p.1.2, p.2) = q then 1 else 0)

def TB {C : Type*} (A B : Type*) [DecidableEq A] [DecidableEq B] (φ : C → ℂ) :
    Matrix (A × (B × C)) (A × B) ℂ :=
  Matrix.of fun p q => φ p.2.2 * (if (p.1, p.2.1) = q then 1 else 0)

lemma delta_sum {Y : Type*} [Fintype Y] [DecidableEq Y] (q q' : Y) :
    ∑ p : Y, (if p = q then (1 : ℂ) else 0) * (if p = q' then 1 else 0) =
      if q = q' then 1 else 0 := by
  by_cases h : q = q'
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    by_cases hp : p = q
    · subst hp; simp [h]
    · simp [hp]

lemma TA_iso {C A B : Type*} [Fintype C] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (φ : C → ℂ) (hφ : ∑ c, star (φ c) * φ c = 1) : (TA A B φ)ᴴ * TA A B φ = 1 := by
  ext q q'
  simp only [TA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  simp only [star_mul', star_star, apply_ite star, star_one, star_zero]
  have key : ∀ c, ∑ x_1 : A, ∑ x_2 : B, (φ c * if (x_1, x_2) = q then (1:ℂ) else 0) *
      (star (φ c) * if (x_1, x_2) = q' then (1:ℂ) else 0) =
      (φ c * star (φ c)) * (if q = q' then 1 else 0) := by
    intro c
    rw [← delta_sum q q', Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun c _ => key c), ← Finset.sum_mul]
  have : ∑ c, φ c * star (φ c) = 1 := by
    rw [← hφ]; exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)
  rw [this, one_mul]

lemma TB_iso {C A B : Type*} [Fintype C] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (φ : C → ℂ) (hφ : ∑ c, star (φ c) * φ c = 1) : (TB A B φ)ᴴ * TB A B φ = 1 := by
  ext q q'
  simp only [TB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  simp only [star_mul', star_star, apply_ite star, star_one, star_zero]
  have key : ∀ s t : ℂ, ∑ c, (star (φ c) * s) * (φ c * t) = s * t := by
    intro s t
    have : ∀ c, (star (φ c) * s) * (φ c * t) = (star (φ c) * φ c) * (s * t) := fun c => by ring
    simp only [this, ← Finset.sum_mul, hφ, one_mul]
  have key2 : ∀ (x : A) (x_1 : B), ∑ x_2 : C, (star (φ x_2) * if (x, x_1) = q then (1:ℂ) else 0) *
      (φ x_2 * if (x, x_1) = q' then (1:ℂ) else 0) =
      (if (x, x_1) = q then (1:ℂ) else 0) * (if (x, x_1) = q' then (1:ℂ) else 0) :=
    fun x x_1 => key _ _
  simp only [key2]
  rw [← delta_sum q q', Fintype.sum_prod_type]

lemma appA_eq {C A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst (appendAncillaA φ ρ) =
      TA A B φ * partialTransposeFirst ρ * (TA A B φ)ᴴ := by
  ext p p'
  simp only [partialTransposeFirst, appendAncillaA, TA, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  simp only [apply_ite star, star_star, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  ring

lemma appB_eq {C A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst (appendAncillaB φ ρ) =
      TB A B φ * partialTransposeFirst ρ * (TB A B φ)ᴴ := by
  ext p p'
  simp only [partialTransposeFirst, appendAncillaB, TB, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  simp only [apply_ite star, star_star, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  ring


lemma card_pos_of_phi {C : Type*} [Fintype C] (φ : C → ℂ) (hφ : ∑ c, star (φ c) * φ c = 1) :
    1 ≤ Fintype.card C := by
  rw [Nat.one_le_iff_ne_zero]
  intro h
  haveI : IsEmpty C := Fintype.card_eq_zero_iff.1 h
  simp at hφ

lemma i_A {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (φ : C → ℂ) (hφ : ∑ c, star (φ c) * φ c = 1) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : IsDensityMatrix ρ) :
    (partialTransposeFirst (appendAncillaA φ ρ)).charpoly =
        Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
          (partialTransposeFirst ρ).charpoly ∧
      traceNorm (partialTransposeFirst (appendAncillaA φ ρ)) =
        traceNorm (partialTransposeFirst ρ) := by
  rw [appA_eq]
  have hT := TA_iso (A := A) (B := B) φ hφ
  have hc := card_pos_of_phi φ hφ
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card C = k + 1 := ⟨Fintype.card C - 1, by omega⟩
  refine ⟨?_, iso_traceNorm _ hT _ (ptf_herm hρ.1.isHermitian)⟩
  have hle : Fintype.card (A × B) ≤ Fintype.card ((C × A) × B) := by
    simp only [Fintype.card_prod, hk]
    nlinarith [Nat.zero_le (Fintype.card A * Fintype.card B), Nat.zero_le (k * Fintype.card A * Fintype.card B)]
  rw [iso_charpoly _ hT _ hle]
  congr 2
  simp only [Fintype.card_prod, hk, Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

lemma i_B {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (φ : C → ℂ) (hφ : ∑ c, star (φ c) * φ c = 1) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : IsDensityMatrix ρ) :
    (partialTransposeFirst (appendAncillaB φ ρ)).charpoly =
        Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
          (partialTransposeFirst ρ).charpoly ∧
      traceNorm (partialTransposeFirst (appendAncillaB φ ρ)) =
        traceNorm (partialTransposeFirst ρ) := by
  rw [appB_eq]
  have hT := TB_iso (A := A) (B := B) φ hφ
  have hc := card_pos_of_phi φ hφ
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card C = k + 1 := ⟨Fintype.card C - 1, by omega⟩
  refine ⟨?_, iso_traceNorm _ hT _ (ptf_herm hρ.1.isHermitian)⟩
  have hle : Fintype.card (A × B) ≤ Fintype.card (A × (B × C)) := by
    simp only [Fintype.card_prod, hk]
    nlinarith [Nat.zero_le (Fintype.card A * Fintype.card B), Nat.zero_le (k * Fintype.card A * Fintype.card B)]
  rw [iso_charpoly _ hT _ hle]
  congr 2
  simp only [Fintype.card_prod, hk, Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

end I

section Pinch

lemma proj_psd {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℂ) (hH : Pᴴ = P)
    (hI : P * P = P) : (1 - P).PosSemidef := by
  have h : (1 - P) = (1 - P)ᴴ * (1 - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hI]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma pinch_main {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
    (Q : ι → Matrix Y Y ℂ) (hH : ∀ i, (Q i)ᴴ = Q i) (hI : ∀ i, Q i * Q i = Q i)
    (hO : ∀ i j, i ≠ j → Q i * Q j = 0) (R : Matrix Y Y ℂ) (hR : R.IsHermitian) :
    ∑ i, traceNorm (Q i * R * Q i) = traceNorm (∑ i, Q i * R * Q i) ∧
      traceNorm (∑ i, Q i * R * Q i) ≤ traceNorm R := by
  set S : ι → Matrix Y Y ℂ := fun i => Q i * R * Q i with hSdef
  have hSh : ∀ i, (S i).IsHermitian := by
    intro i
    show (Q i * R * Q i)ᴴ = Q i * R * Q i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, hR.eq, Matrix.mul_assoc]
  have hSS : (∑ i, S i).IsHermitian := by
    show (∑ i, S i)ᴴ = ∑ i, S i
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => hSh i)
  have hQS : ∀ i, Q i * S i = S i := fun i => by
    simp only [hSdef]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hI]
  have hSQ : ∀ i, S i * Q i = S i := fun i => by
    simp only [hSdef]; rw [Matrix.mul_assoc, hI]
  have hSQ' : ∀ i j, i ≠ j → S i * Q j = 0 := fun i j hij => by
    simp only [hSdef]; rw [Matrix.mul_assoc, hO i j hij, Matrix.mul_zero]
  set P := ∑ i, Q i with hP
  have hPH : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl (fun i _ => hH i)
  have hPI : P * P = P := by
    rw [hP, Finset.sum_mul_sum]
    calc ∑ i, ∑ j, Q i * Q j = ∑ i, Q i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_eq_single i (fun j _ hj => hO i j (Ne.symm hj)) (fun h => absurd (Finset.mem_univ _) h)]
          exact hI i
      _ = _ := rfl
  choose U hUh h1 h2 heq using fun i => duality_exists (hSh i)
  set W := ∑ i, Q i * U i * Q i with hW
  have hW1 : (1 - W).PosSemidef := by
    have : 1 - W = (1 - P) + ∑ i, Q i * (1 - U i) * Q i := by
      have : ∑ i, Q i * (1 - U i) * Q i = P - W := by
        rw [hP, hW, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hI]
      rw [this]; abel
    rw [this]
    refine (proj_psd P hPH hPI).add (Matrix.posSemidef_sum _ (fun i _ => ?_))
    have := (h1 i).mul_mul_conjTranspose_same (Q i)
    rwa [hH] at this
  have hW2 : (1 + W).PosSemidef := by
    have : 1 + W = (1 - P) + ∑ i, Q i * (1 + U i) * Q i := by
      have : ∑ i, Q i * (1 + U i) * Q i = P + W := by
        rw [hP, hW, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hI]
      rw [this]; abel
    rw [this]
    refine (proj_psd P hPH hPI).add (Matrix.posSemidef_sum _ (fun i _ => ?_))
    have := (h2 i).mul_mul_conjTranspose_same (Q i)
    rwa [hH] at this
  have tr1 : (R * W).trace.re = ∑ i, traceNorm (S i) := by
    rw [hW, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← heq i]
    have : (R * (Q i * U i * Q i)).trace = (S i * U i).trace := by
      simp only [hSdef]
      rw [show R * (Q i * U i * Q i) = (R * Q i * U i) * Q i by simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [this]
  have tr2 : ((∑ i, S i) * W).trace.re = ∑ i, traceNorm (S i) := by
    rw [hW, Finset.sum_mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_eq_single i]
    · rw [← heq i]
      have : (S i * (Q i * U i * Q i)).trace = (S i * U i).trace := by
        rw [show S i * (Q i * U i * Q i) = (S i * Q i * U i) * Q i by simp [Matrix.mul_assoc],
          Matrix.trace_mul_comm, hSQ]
        rw [← Matrix.mul_assoc, hQS]
      rw [this]
    · intro j _ hj
      have : S i * (Q j * U j * Q j) = 0 := by
        rw [show S i * (Q j * U j * Q j) = (S i * Q j) * U j * Q j by simp [Matrix.mul_assoc],
          hSQ' i j (Ne.symm hj)]
        simp
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : traceNorm (∑ i, S i) ≤ ∑ i, traceNorm (S i) := by
    obtain ⟨U0, _, g1, g2, g3⟩ := duality_exists hSS
    rw [← g3, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_le_sum (fun i _ => duality_le (hSh i) g1 g2)
  have hge1 : ∑ i, traceNorm (S i) ≤ traceNorm (∑ i, S i) := by
    rw [← tr2]; exact duality_le hSS hW1 hW2
  have hEq : ∑ i, traceNorm (S i) = traceNorm (∑ i, S i) := le_antisymm hge1 hle1
  refine ⟨hEq, ?_⟩
  rw [← hEq, ← tr1]
  exact duality_le hR hW1 hW2

end Pinch

section Iii
open QAlgorithms QAlgorithms.Entanglement

lemma ptf_sum {A B ι : Type*} [Fintype ι] (f : ι → Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst (∑ i, f i) = ∑ i, partialTransposeFirst (f i) := by
  ext p q; simp [partialTransposeFirst, Matrix.sum_apply]

lemma herm_mapstar {A : Type*} [Fintype A] {P : Matrix A A ℂ} (hP : P.IsHermitian) :
    (P.map star)ᴴ = P.map star := by
  ext i j
  have := congrFun (congrFun hP.eq j) i
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at this ⊢
  rw [← this]; simp

lemma idem_mapstar {A : Type*} [Fintype A] {P : Matrix A A ℂ} (hP : P * P = P) :
    P.map star * P.map star = P.map star := by
  have h := congrArg (fun M : Matrix A A ℂ => M.map (starRingEnd ℂ)) hP
  simp only [Matrix.map_mul] at h
  exact h

lemma iii_main {A B ι : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]
    (PA : ι → Matrix A A ℂ) (PB : ι → Matrix B B ℂ)
    (hA : ∀ i, (PA i).IsHermitian ∧ PA i * PA i = PA i)
    (hB : ∀ i, (PB i).IsHermitian ∧ PB i * PB i = PB i)
    (hO : ∀ i j, i ≠ j → PA i ⊗ₖ PB i * (PA j ⊗ₖ PB j) = 0)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    ∑ i, traceNorm (partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) =
        traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ∧
      traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ≤
        traceNorm (partialTransposeFirst ρ) := by
  classical
  set Q : ι → Matrix (A × B) (A × B) ℂ := fun i => (PA i).map star ⊗ₖ PB i with hQ
  have hQH : ∀ i, (Q i)ᴴ = Q i := fun i => by
    simp only [hQ]
    rw [Matrix.conjTranspose_kronecker, herm_mapstar (hA i).1, (hB i).1.eq]
  have hQI : ∀ i, Q i * Q i = Q i := fun i => by
    simp only [hQ]
    rw [← Matrix.mul_kronecker_mul, idem_mapstar (hA i).2, (hB i).2]
  have hQO : ∀ i j, i ≠ j → Q i * Q j = 0 := fun i j hij => by
    have h := hO i j hij
    simp only [hQ]
    rw [← Matrix.mul_kronecker_mul] at h ⊢
    ext ⟨a, b⟩ ⟨a', b'⟩
    have h' := congrFun (congrFun h (a, b)) (a', b')
    simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at h' ⊢
    rcases mul_eq_zero.1 h' with h1 | h1
    · have : ((PA i).map star * (PA j).map star) a a' = 0 := by
        have e : (PA i).map star * (PA j).map star = (PA i * PA j).map star :=
          (Matrix.map_mul (f := starRingEnd ℂ)).symm
        rw [e, Matrix.map_apply, h1, star_zero]
      rw [this, zero_mul]
    · rw [h1, mul_zero]
  have hR := ptf_herm hρ.1.isHermitian
  have key : ∀ i, partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i)) =
      Q i * partialTransposeFirst ρ * Q i := by
    intro i
    have hXH : (PA i ⊗ₖ PB i)ᴴ = PA i ⊗ₖ PB i := by
      rw [Matrix.conjTranspose_kronecker, (hA i).1.eq, (hB i).1.eq]
    have hfac : PA i ⊗ₖ PB i = (PA i ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ PB i) := by
      rw [← Matrix.mul_kronecker_mul]; simp
    have hQfac : Q i = ((PA i).map star ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ PB i) := by
      simp only [hQ]
      rw [← Matrix.mul_kronecker_mul]; simp
    have e1 : PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i) =
        (PA i ⊗ₖ (1 : Matrix B B ℂ)) * (((1 : Matrix A A ℂ) ⊗ₖ PB i) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ PB i)ᴴ) *
          (PA i ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
      calc PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i) = PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i)ᴴ := by rw [hXH]
        _ = _ := by
          rw [hfac]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e1, ptf_kronL, ptf_kronR]
    calc _ = Q i * partialTransposeFirst ρ * (Q i)ᴴ := by
          rw [hQfac]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hQH i]
  have hsum : partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i)) =
      ∑ i, Q i * partialTransposeFirst ρ * Q i := by
    rw [ptf_sum]; exact Finset.sum_congr rfl (fun i _ => key i)
  simp only [key, hsum]
  exact pinch_main Q hQH hQI hQO _ hR

end Iii

open QAlgorithms QAlgorithms.Entanglement in
theorem ref39_aux {A B C ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype ι] :
    -- i) pure local ancilla on Alice's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaA φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaA φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- i) pure local ancilla on Bob's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaB φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaB φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- ii) a unitary of Alice
    (∀ U ∈ Matrix.unitaryGroup A ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst ((U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- ii) a unitary of Bob
    (∀ V ∈ Matrix.unitaryGroup B ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ V) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- iii) local projections with subselection
    (∀ (PA : ι → Matrix A A ℂ) (PB : ι → Matrix B B ℂ),
      (∀ i, (PA i).IsHermitian ∧ PA i * PA i = PA i) →
      (∀ i, (PB i).IsHermitian ∧ PB i * PB i = PB i) →
      (∀ i j, i ≠ j → PA i ⊗ₖ PB i * (PA j ⊗ₖ PB j) = 0) →
      ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
        ∑ i, traceNorm (partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) =
            traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ∧
          traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ≤
            traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Alice
    (∀ ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaA ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Bob
    (∀ ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaB ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) := by
  refine ⟨fun φ hφ ρ hρ => i_A φ hφ ρ hρ, fun φ hφ ρ hρ => i_B φ hφ ρ hρ,
    fun U hU ρ _ => ii_A U hU ρ, fun V hV ρ _ => ii_B V hV ρ,
    fun PA PB hA hB hO ρ hρ => iii_main PA PB hA hB hO ρ hρ,
    fun ρ hρ => iv_A ρ hρ, fun ρ hρ => iv_B ρ hρ⟩

end LogNegMonotone

open LogNegMonotone QAlgorithms QAlgorithms.Entanglement in
theorem solution {A B C ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype ι] :
    -- i) pure local ancilla on Alice's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaA φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaA φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- i) pure local ancilla on Bob's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaB φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaB φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- ii) a unitary of Alice
    (∀ U ∈ Matrix.unitaryGroup A ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst ((U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- ii) a unitary of Bob
    (∀ V ∈ Matrix.unitaryGroup B ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ V) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- iii) local projections with subselection
    (∀ (PA : ι → Matrix A A ℂ) (PB : ι → Matrix B B ℂ),
      (∀ i, (PA i).IsHermitian ∧ PA i * PA i = PA i) →
      (∀ i, (PB i).IsHermitian ∧ PB i * PB i = PB i) →
      (∀ i j, i ≠ j → PA i ⊗ₖ PB i * (PA j ⊗ₖ PB j) = 0) →
      ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
        ∑ i, traceNorm (partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) =
            traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ∧
          traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ≤
            traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Alice
    (∀ ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaA ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Bob
    (∀ ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaB ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) := LogNegMonotone.ref39_aux
