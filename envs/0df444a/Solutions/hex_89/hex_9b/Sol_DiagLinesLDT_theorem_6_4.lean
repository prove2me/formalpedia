-- Prove2me | solution 1 for DiagLinesLDT.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:57:08.374065+00:00
-- url     : https://prove2.me/submissions/79614328-c2b0-48ee-8723-b4843a62bc1d

import Mathlib
import Definitions.hex_1f.hex_08.Def_DiagLinesLDT_Gamma
import Definitions.hex_12.hex_ea.Def_DiagLinesLDT_reducedAcc

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace DiagLinesLDT

section froSec
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Frobenius norm. -/
noncomputable def fro (X : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

lemma fro_nonneg (X : Matrix ι ι ℂ) : 0 ≤ fro X :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma fro_eq (X : Matrix ι ι ℂ) : (fro X : ℂ) = (Xᴴ * X).trace := by
  rw [fro, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [Complex.star_def, Complex.conj_mul']

lemma fro_eq_zero {X : Matrix ι ι ℂ} (h : fro X = 0) : X = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg ‖X i j‖))).1 h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖X i j‖)).1 h1 j
    (Finset.mem_univ _)
  simpa using h2

lemma fro_real_ext {x y : ℝ} (h : (x : ℂ) = (y : ℂ)) : x = y := Complex.ofReal_injective h

variable {β : Type*} [Fintype β]

lemma fro_mul_right_sum (X : Matrix ι ι ℂ) (P : β → Matrix ι ι ℂ) (hP : ∀ b, (P b)ᴴ = P b)
    (hP2 : ∀ b, P b * P b = P b) (hs : ∑ b, P b = 1) :
    ∑ b, fro (X * P b) = fro X := by
  apply fro_real_ext
  push_cast
  simp_rw [fro_eq, conjTranspose_mul, hP]
  have : ∀ b, (P b * Xᴴ * (X * P b)).trace = (Xᴴ * X * P b).trace := by
    intro b
    rw [show P b * Xᴴ * (X * P b) = P b * (Xᴴ * X * P b) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, hP2]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, Matrix.mul_one]

lemma fro_mul_left_sum (X : Matrix ι ι ℂ) (P : β → Matrix ι ι ℂ) (hP : ∀ b, (P b)ᴴ = P b)
    (hP2 : ∀ b, P b * P b = P b) (hs : ∑ b, P b = 1) :
    ∑ b, fro (P b * X) = fro X := by
  apply fro_real_ext
  push_cast
  simp_rw [fro_eq, conjTranspose_mul, hP]
  have : ∀ b, (Xᴴ * P b * (P b * X)).trace = (Xᴴ * P b * X).trace := by
    intro b
    rw [show Xᴴ * P b * (P b * X) = Xᴴ * (P b * P b) * X by simp only [Matrix.mul_assoc], hP2]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one]

lemma fro_sub_proj (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = A)
    (hB2 : B * B = B) : (fro (A - B) : ℂ) = A.trace + B.trace - 2 * (A * B).trace := by
  rw [fro_eq, conjTranspose_sub, hA, hB, sub_mul, mul_sub, mul_sub, hA2, hB2,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  ring

lemma fro_four (T1 T2 T3 T4 : Matrix ι ι ℂ) :
    fro (T1 + T2 - T3 - T4) ≤ 4 * (fro T1 + fro T2 + fro T3 + fro T4) := by
  unfold fro
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  simp only [Matrix.sub_apply, Matrix.add_apply]
  have h : ‖T1 i j + T2 i j - T3 i j - T4 i j‖ ≤
      ‖T1 i j‖ + ‖T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by
    calc ‖T1 i j + T2 i j - T3 i j - T4 i j‖
        ≤ ‖T1 i j + T2 i j - T3 i j‖ + ‖T4 i j‖ := norm_sub_le _ _
      _ ≤ ‖T1 i j + T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖T1 i j‖ + ‖T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖T1 i j + T2 i j - T3 i j - T4 i j‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖T1 i j‖ - ‖T2 i j‖), sq_nonneg (‖T1 i j‖ - ‖T3 i j‖),
    sq_nonneg (‖T1 i j‖ - ‖T4 i j‖), sq_nonneg (‖T2 i j‖ - ‖T3 i j‖),
    sq_nonneg (‖T2 i j‖ - ‖T4 i j‖), sq_nonneg (‖T3 i j‖ - ‖T4 i j‖),
    norm_nonneg (T1 i j), norm_nonneg (T2 i j), norm_nonneg (T3 i j), norm_nonneg (T4 i j)]

/-- Projections of a PVM are mutually orthogonal. -/
lemma pvm_orth {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {G : Λ → Matrix ι ι ℂ}
    (hG : MIPRE.IsPVM G) {g h : Λ} (hgh : g ≠ h) : G g * G h = 0 := by
  have hs := fro_mul_left_sum (G g) G hG.isSelfAdjoint hG.idem hG.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hG.idem g, add_eq_left] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => fro_nonneg (G k * G g))).1 hs h
    (Finset.mem_erase.2 ⟨Ne.symm hgh, Finset.mem_univ _⟩)
  have h0 := fro_eq_zero hz
  have : (G h * G g)ᴴ = G g * G h := by
    rw [conjTranspose_mul, hG.isSelfAdjoint, hG.isSelfAdjoint]
  rw [← this, h0, conjTranspose_zero]

end froSec

lemma expect_maxEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    expect (maxEnt ι) M N = ((M * Nᵀ).trace / (Fintype.card ι : ℂ)).re := by
  have hs : ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹
      = (Fintype.card ι : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have hv : ∀ i k, ((M ⊗ₖ N).mulVec (maxEnt ι)) (i, k)
      = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ∑ j, M i j * N k j := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, maxEnt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  unfold expect
  congr 1
  simp only [dotProduct, Fintype.sum_prod_type, hv, Pi.star_apply, maxEnt]
  rw [Matrix.trace, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp only [if_true, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [← mul_assoc, hs, mul_comm]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

lemma gamma_fro {U Ans ι : Type*} [Fintype Ans] [Fintype ι] [DecidableEq ι]
    (A : U → Ans → Matrix ι ι ℂ) (u v : U) :
    Gamma A u v = ∑ a, ∑ b, fro (A u a * A v b - A v b * A u a) / (Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold Gamma
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  set M := A u a * A v b - A v b * A u a
  have hv : ∀ i k, ((M ⊗ₖ (1 : Matrix ι ι ℂ)).mulVec (maxEnt ι)) (i, k)
      = M i k * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, maxEnt]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl, Ne.symm hl]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hkl : k = l
      · subst hkl; simp [hj]
      · simp [hkl]
    · simp
  rw [Fintype.sum_prod_type, fro, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hn, div_eq_mul_inv]

theorem theorem_6_4 {U Ans ι Ω : Type*} [Fintype U] [Fintype Ans] [DecidableEq Ans]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (A : U → Ans → Matrix ι ι ℂ) (hA : ∀ u, MIPRE.IsPVM (A u))
    (ev : Ω → U → Ans) (G : Ω → Matrix ι ι ℂ) (hG : MIPRE.IsPVM G) :
    uniformAvg (fun u => ∑ a, ∑ g with ev g u = a, expect (maxEnt ι) (A u a) (G g)) ≤
      1 - (1 / 32) * uniformAvg (fun u => uniformAvg fun v => Gamma A u v) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hΓ : ∀ u v, Gamma A u v = 0 := by intro u v; simp [Gamma]
    have he : ∀ M N : Matrix ι ι ℂ, expect (maxEnt ι) M N = 0 := by
      intro M N; simp [expect, dotProduct]
    simp [uniformAvg, hΓ, he]
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [uniformAvg]
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  -- coarse-grained global measurement
  set N : U → Ans → Matrix ι ι ℂ := fun u a => ∑ g ∈ Finset.univ.filter (fun g => ev g u = a), G g
    with hNdef
  have hGG : ∀ g h, G g * G h = if g = h then G g else 0 := by
    intro g h
    by_cases hgh : g = h
    · subst hgh; rw [if_pos rfl, hG.idem]
    · rw [if_neg hgh, pvm_orth hG hgh]
  have hNN : ∀ u a v b, N u a * N v b =
      ∑ g ∈ Finset.univ.filter (fun g => ev g u = a ∧ ev g v = b), G g := by
    intro u a v b
    simp only [hNdef]
    rw [Finset.sum_mul_sum]
    simp_rw [hGG]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : ev g u = a <;> by_cases h2 : ev g v = b <;> simp [h1, h2]
  have hNcomm : ∀ u a v b, N u a * N v b = N v b * N u a := by
    intro u a v b
    rw [hNN, hNN]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g; simp [and_comm]
  have hNh : ∀ u a, (N u a)ᴴ = N u a := by
    intro u a
    simp only [hNdef]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl (fun g _ => hG.isSelfAdjoint g)
  have hN2 : ∀ u a, N u a * N u a = N u a := by
    intro u a
    rw [hNN]
    simp only [hNdef, and_self]
  have hNs : ∀ u, ∑ a, N u a = 1 := by
    intro u
    simp only [hNdef]
    rw [Finset.sum_fiberwise Finset.univ (fun g => ev g u) G]
    exact hG.sum_eq_one
  set B : U → Ans → Matrix ι ι ℂ := fun u a => (N u a)ᵀ with hBdef
  have hBh : ∀ u a, (B u a)ᴴ = B u a := by
    intro u a
    simp only [hBdef]
    rw [show (N u a)ᵀᴴ = ((N u a)ᴴ)ᵀ by ext i j; simp, hNh]
  have hB2 : ∀ u a, B u a * B u a = B u a := by
    intro u a
    simp only [hBdef]
    rw [← transpose_mul, hN2]
  have hBs : ∀ u, ∑ a, B u a = 1 := by
    intro u
    simp only [hBdef]
    rw [← transpose_sum, hNs, transpose_one]
  have hBcomm : ∀ u a v b, B u a * B v b = B v b * B u a := by
    intro u a v b
    simp only [hBdef]
    rw [← transpose_mul, ← transpose_mul, hNcomm]
  -- consistency in trace form
  set cR : U → ℝ := fun u => (∑ a, (A u a * B u a).trace).re with hcR
  have hc : ∀ u, ∑ a, ∑ g with ev g u = a, expect (maxEnt ι) (A u a) (G g) = cR u / d := by
    intro u
    simp only [hcR, expect_maxEnt, ← Complex.re_sum, ← Finset.sum_div]
    rw [show ((Fintype.card ι : ℂ)) = ((d : ℝ) : ℂ) by rw [hd]; push_cast; rfl,
      Complex.div_ofReal_re]
    congr 2
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hBdef, hNdef]
    rw [transpose_sum, Finset.mul_sum, trace_sum]
  have hX : ∀ u, ∑ a, fro (A u a - B u a) = 2 * d - 2 * cR u := by
    intro u
    have h1 : ((∑ a, fro (A u a - B u a) : ℝ) : ℂ)
        = 2 * (d : ℂ) - 2 * ∑ a, (A u a * B u a).trace := by
      push_cast
      simp_rw [fro_sub_proj _ _ ((hA u).isSelfAdjoint _) (hBh u _) ((hA u).idem _) (hB2 u _)]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Matrix.trace_sum, ← Matrix.trace_sum,
        (hA u).sum_eq_one, hBs, Matrix.trace_one, ← Finset.mul_sum, hd]
      push_cast; ring
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2, hcR]
    simp
  have hΓ : ∀ u v, Gamma A u v ≤ 32 - 16 * (cR u / d) - 16 * (cR v / d) := by
    intro u v
    have hC : ∀ a b, A u a * A v b - A v b * A u a =
        (A u a - B u a) * A v b + B u a * (A v b - B v b) - A v b * (A u a - B u a) -
          (A v b - B v b) * B u a := by
      intro a b
      simp only [sub_mul, mul_sub]
      rw [hBcomm u a v b]
      abel
    have hsum : ∑ a, ∑ b, fro (A u a * A v b - A v b * A u a) ≤
        8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
      have e1 : ∑ a, ∑ b, fro ((A u a - B u a) * A v b) = ∑ a, fro (A u a - B u a) :=
        Finset.sum_congr rfl (fun a _ =>
          fro_mul_right_sum _ (A v) (hA v).isSelfAdjoint (hA v).idem (hA v).sum_eq_one)
      have e2 : ∑ a, ∑ b, fro (B u a * (A v b - B v b)) = ∑ b, fro (A v b - B v b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun b _ =>
          fro_mul_left_sum _ (B u) (hBh u) (hB2 u) (hBs u))
      have e3 : ∑ a, ∑ b, fro (A v b * (A u a - B u a)) = ∑ a, fro (A u a - B u a) :=
        Finset.sum_congr rfl (fun a _ =>
          fro_mul_left_sum _ (A v) (hA v).isSelfAdjoint (hA v).idem (hA v).sum_eq_one)
      have e4 : ∑ a, ∑ b, fro ((A v b - B v b) * B u a) = ∑ b, fro (A v b - B v b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun b _ =>
          fro_mul_right_sum _ (B u) (hBh u) (hB2 u) (hBs u))
      simp_rw [hC]
      calc ∑ a, ∑ b, fro ((A u a - B u a) * A v b + B u a * (A v b - B v b) -
              A v b * (A u a - B u a) - (A v b - B v b) * B u a)
          ≤ ∑ a, ∑ b, 4 * (fro ((A u a - B u a) * A v b) + fro (B u a * (A v b - B v b)) +
              fro (A v b * (A u a - B u a)) + fro ((A v b - B v b) * B u a)) :=
            Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => fro_four _ _ _ _))
        _ = 4 * (∑ a, ∑ b, fro ((A u a - B u a) * A v b) + ∑ a, ∑ b, fro (B u a * (A v b - B v b)) +
              ∑ a, ∑ b, fro (A v b * (A u a - B u a)) + ∑ a, ∑ b, fro ((A v b - B v b) * B u a)) := by
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        _ = 8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
            rw [e1, e2, e3, e4, hX, hX]; ring
    rw [gamma_fro, ← hd]
    simp_rw [← Finset.sum_div]
    rw [div_le_iff₀ hd0]
    have : (32 - 16 * (cR u / d) - 16 * (cR v / d)) * d = 8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
      field_simp; ring
    rw [this]; exact hsum
  -- average
  unfold uniformAvg
  simp_rw [hc]
  rw [← hn]
  have hsum : ∑ u, (∑ v, Gamma A u v) / n ≤ ∑ u, (∑ v, (32 - 16 * (cR u / d) - 16 * (cR v / d))) / n := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => hΓ u v)) hn0.le
  have hval : ∑ u, (∑ v, (32 - 16 * (cR u / d) - 16 * (cR v / d))) / n
      = 32 * n - 32 * ∑ u, cR u / d := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
      ← Finset.mul_sum, ← Finset.sum_div]
    field_simp
    ring
  rw [hval] at hsum
  rw [div_le_iff₀ hn0]
  have : (1 - 1 / 32 * ((∑ u, (∑ v, Gamma A u v) / n) / n)) * n
      = n - (1 / 32) * ∑ u, (∑ v, Gamma A u v) / n := by
    field_simp
  rw [this]
  linarith

end DiagLinesLDT

open DiagLinesLDT in
theorem solution {U Ans ι Ω : Type*} [Fintype U] [Fintype Ans] [DecidableEq Ans]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (A : U → Ans → Matrix ι ι ℂ) (hA : ∀ u, MIPRE.IsPVM (A u))
    (ev : Ω → U → Ans) (G : Ω → Matrix ι ι ℂ) (hG : MIPRE.IsPVM G) :
    uniformAvg (fun u => ∑ a, ∑ g with ev g u = a, expect (maxEnt ι) (A u a) (G g)) ≤
      1 - (1 / 32) * uniformAvg (fun u => uniformAvg fun v => Gamma A u v) :=
  DiagLinesLDT.theorem_6_4 A hA ev G hG

#print axioms solution
