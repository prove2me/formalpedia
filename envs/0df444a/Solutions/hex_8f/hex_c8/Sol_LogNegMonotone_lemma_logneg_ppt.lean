-- Prove2me | solution 1 for LogNegMonotone.lemma_logneg_ppt
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:00:40.707166+00:00
-- url     : https://prove2.me/submissions/41f620cb-2d59-4016-a887-4e32c6df7cc2

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder MatrixOrder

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




open Entanglement in
lemma ptf_involutive {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) :
    partialTransposeFirst (partialTransposeFirst X) = X := rfl

def PTlin (A B : Type*) : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := QAlgorithms.Entanglement.partialTransposeFirst
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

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

lemma ptf_smul {A B : Type*} (c : ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    QAlgorithms.Entanglement.partialTransposeFirst (c • X) =
      c • QAlgorithms.Entanglement.partialTransposeFirst X := rfl

lemma traceNorm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : 0 ≤ c)
    (M : Matrix ι ι ℂ) : traceNorm ((c : ℂ) • M) = c * traceNorm M := by
  unfold traceNorm
  have hA : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have h1 : ((c : ℂ) • M)ᴴ * ((c : ℂ) • M) = (c^2 : ℝ) • (Mᴴ * M) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq]
    rw [← Complex.coe_smul]; simp
  have h2 : cfc Real.sqrt ((c^2 : ℝ) • (Mᴴ * M)) = c • cfc Real.sqrt (Mᴴ * M) := by
    rw [← cfc_comp_smul (c^2) Real.sqrt (Mᴴ * M) 
      ((Matrix.finite_real_spectrum (A := (Mᴴ * M))).image _ |>.continuousOn _) hA.isSelfAdjoint,
      ← cfc_smul (a := Mᴴ * M) c Real.sqrt (cfc_cont _ _)]
    refine cfc_congr (fun x hx => ?_)
    simp [smul_eq_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [h1, h2]
  simp [Matrix.trace_smul]



lemma jensen_aux {ι : Type*} [Fintype ι] (p n : ι → ℝ) (N : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hnp : ∀ i, 0 < p i → p i ≤ n i) (hn0 : ∀ i, 0 ≤ n i)
    (hsum : ∑ i, n i ≤ N) :
    ∑ i, (if 0 < p i then p i * Real.logb 2 (n i / p i) else 0) ≤ Real.logb 2 N := by
  have hex : ∃ i, 0 < p i := by
    by_contra h
    push_neg at h
    have : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hp i))
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hN : 0 < N := by
    have h1 : n i0 ≤ ∑ i, n i := Finset.single_le_sum (fun i _ => hn0 i) (Finset.mem_univ i0)
    have := hnp i0 hi0
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ i, (if 0 < p i then p i * Real.logb 2 (n i / p i) else 0) * Real.log 2
      ≤ p i * Real.log N + n i / N - p i := by
    intro i
    by_cases h : 0 < p i
    · simp only [h, if_true]
      have hn : 0 < n i := lt_of_lt_of_le h (hnp i h)
      have h1 : Real.log (n i / p i / N) ≤ n i / p i / N - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hN.ne', Real.log_div hn.ne' h.ne'] at h1
      have : p i * Real.logb 2 (n i / p i) * Real.log 2 = p i * Real.log (n i / p i) := by
        rw [Real.logb]; field_simp
      rw [this, Real.log_div hn.ne' h.ne']
      have h2 : p i * (Real.log (n i) - Real.log (p i) - Real.log N) ≤ p i * (n i / p i / N - 1) :=
        mul_le_mul_of_nonneg_left h1 h.le
      have h3 : p i * (n i / p i / N - 1) = n i / N - p i := by field_simp
      nlinarith
    · have : p i = 0 := le_antisymm (not_lt.1 h) (hp i)
      simp only [h, if_false, this]
      simp
      exact div_nonneg (hn0 i) hN.le
  have hsumk : (∑ i, (if 0 < p i then p i * Real.logb 2 (n i / p i) else 0)) * Real.log 2
      ≤ Real.log N := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ i, (p i * Real.log N + n i / N - p i) := Finset.sum_le_sum (fun i _ => key i)
      _ = Real.log N + (∑ i, n i) / N - 1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hp1]; ring
      _ ≤ Real.log N := by
        have : (∑ i, n i) / N ≤ 1 := (div_le_one hN).2 hsum
        linarith
  rw [Real.logb, le_div_iff₀ hl2]
  exact hsumk

lemma traceNorm_ge_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : H.trace.re ≤ traceNorm H := by
  rw [traceNorm_herm hH]
  have hm := (cfc_psd H (fun x : ℝ => max (-x) 0) (fun x => le_max_right _ _)).trace_nonneg
  have hm' := (Complex.nonneg_iff.1 hm).1
  have hd := herm_decomp hH
  have : H.trace.re = (cfc (fun x : ℝ => max x 0) H).trace.re - (cfc (fun x : ℝ => max (-x) 0) H).trace.re := by
    conv_lhs => rw [hd]
    rw [Matrix.trace_sub, Complex.sub_re]
  rw [this]; linarith

lemma cp_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ}
    (h : IsCompletelyPositive Ψ) : IsPositiveMap Ψ := by
  intro X hX
  have h1 := h 1 (Matrix.of fun (p q : Fin 1 × ι) => X p.2 q.2)
    (hX.submatrix (fun p : Fin 1 × ι => p.2))
  have h2 := h1.submatrix (fun j : κ => ((0 : Fin 1), j))
  convert h2 using 1
  ext i j
  rfl



open QAlgorithms.Papers.Independent.Independent1.P07 QAlgorithms.Entanglement in
theorem lemma_aux {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hΨ : IsCPPTInstrument Ψ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    instrumentAverage logNeg (fun i => Ψ i ρ) ≤ logNeg ρ := by
  have hρH : ρ.IsHermitian := hρ.1.isHermitian
  set R := partialTransposeFirst ρ with hRdef
  have hR : R.IsHermitian := ptf_herm hρH
  let Φ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ :=
    fun i => (PTlin A' B') ∘ₗ (Ψ i) ∘ₗ (PTlin A B)
  have hΦpos : ∀ i, IsPositiveMap (Φ i) := fun i => cp_pos (hΨ.1 i).2
  have hXpsd : ∀ i, (Ψ i ρ).PosSemidef := fun i => cp_pos (hΨ.1 i).1 ρ hρ.1
  have hn : ∀ i, traceNorm (partialTransposeFirst (Ψ i ρ)) ≤
      (Ψ i (partialTransposeFirst (matAbs R))).trace.re := by
    intro i
    have := eq_7_aux (Φ i) (hΦpos i) R hR
    have e1 : Φ i R = partialTransposeFirst (Ψ i ρ) := rfl
    have e2 : (Φ i (matAbs R)).trace = (Ψ i (partialTransposeFirst (matAbs R))).trace := by
      show (partialTransposeFirst (Ψ i (partialTransposeFirst (matAbs R)))).trace = _
      exact ptf_trace _
    rw [e1, e2] at this
    exact this
  have hN : traceNorm R = (matAbs R).trace.re := rfl
  have hsum : ∑ i, traceNorm (partialTransposeFirst (Ψ i ρ)) ≤ traceNorm R := by
    calc _ ≤ ∑ i, (Ψ i (partialTransposeFirst (matAbs R))).trace.re := Finset.sum_le_sum (fun i _ => hn i)
      _ = ((∑ i, Ψ i (partialTransposeFirst (matAbs R))).trace).re := by
        rw [Matrix.trace_sum, Complex.re_sum]
      _ = (matAbs R).trace.re := by
        rw [hΨ.2 (partialTransposeFirst (matAbs R)), ptf_trace]
      _ = traceNorm R := hN.symm
  set p : ι → ℝ := fun i => (Ψ i ρ).trace.re with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => (Complex.nonneg_iff.1 (hXpsd i).trace_nonneg).1
  have hp1 : ∑ i, p i = 1 := by
    have : ((∑ i, Ψ i ρ).trace) = 1 := by
      have := hΨ.2 ρ
      rw [this, hρ.2]
    have h2 := congrArg Complex.re this
    rw [Matrix.trace_sum, Complex.re_sum] at h2
    simpa using h2
  have hnp : ∀ i, 0 < p i → p i ≤ traceNorm (partialTransposeFirst (Ψ i ρ)) := by
    intro i _
    have := traceNorm_ge_trace (ptf_herm (hXpsd i).isHermitian)
    rw [ptf_trace] at this
    exact this
  have hn0 : ∀ i, 0 ≤ traceNorm (partialTransposeFirst (Ψ i ρ)) := by
    intro i
    rw [traceNorm_herm (ptf_herm (hXpsd i).isHermitian)]
    have h1 := (cfc_psd (partialTransposeFirst (Ψ i ρ)) (fun x : ℝ => max x 0) (fun x => le_max_right _ _)).trace_nonneg
    have h2 := (cfc_psd (partialTransposeFirst (Ψ i ρ)) (fun x : ℝ => max (-x) 0) (fun x => le_max_right _ _)).trace_nonneg
    exact add_nonneg (Complex.nonneg_iff.1 h1).1 (Complex.nonneg_iff.1 h2).1
  have hJ := jensen_aux p (fun i => traceNorm (partialTransposeFirst (Ψ i ρ))) (traceNorm R) hp0 hp1 hnp hn0 hsum
  unfold instrumentAverage logNeg
  refine le_trans (le_of_eq ?_) hJ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : 0 < p i
  · have h' : 0 < (Ψ i ρ).trace.re := h
    rw [if_pos h', if_pos h]
    have : partialTransposeFirst ((((Ψ i ρ).trace.re : ℝ) : ℂ)⁻¹ • Ψ i ρ) =
        (((p i)⁻¹ : ℝ) : ℂ) • partialTransposeFirst (Ψ i ρ) := by
      rw [ptf_smul]; simp [hp]
    rw [this, traceNorm_smul _ (inv_nonneg.2 h.le), inv_mul_eq_div]
  · have h' : ¬ 0 < (Ψ i ρ).trace.re := h
    rw [if_neg h', if_neg h]

end LogNegMonotone

open LogNegMonotone QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07 in
theorem solution {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hΨ : IsCPPTInstrument Ψ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    instrumentAverage logNeg (fun i => Ψ i ρ) ≤ logNeg ρ := lemma_aux Ψ hΨ ρ hρ
