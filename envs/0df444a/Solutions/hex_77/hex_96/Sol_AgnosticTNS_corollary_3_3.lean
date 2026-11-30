-- Prove2me | solution 1 for AgnosticTNS.corollary_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:45.440286+00:00
-- url     : https://prove2.me/submissions/d878495c-2629-4d2e-b9f1-cfa2725c9f19

import Mathlib
import Definitions.hex_e0.hex_e7.Def_AgnosticTNS_expVal
import Definitions.hex_61.hex_0b.Def_AgnosticTNS_opNorm
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.LA

noncomputable def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

noncomputable def qf {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

variable {ι : Type} [Fintype ι]

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma star_dot_self (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma nsq_eq_zero {x : ι → ℂ} (h : nsq x = 0) : x = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h i (Finset.mem_univ _)
  simpa using this

lemma nsq_smul (c : ℂ) (x : ι → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma cs (p q : ι → ℂ) : ‖star p ⬝ᵥ q‖ ^ 2 ≤ nsq p * nsq q := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 p : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hp : ‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ ^ 2 = nsq p := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hq : ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖ ^ 2 = nsq q := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  calc ‖star p ⬝ᵥ q‖ ^ 2 ≤ (‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ *
        ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖) ^ 2 := by gcongr
    _ = nsq p * nsq q := by rw [mul_pow, hp, hq]

lemma dot_sum_vecMulVec {m : ℕ} (v : Fin m → ι → ℂ) (u w : ι → ℂ) :
    star u ⬝ᵥ ((∑ i, vecMulVec (v i) (star (v i))) *ᵥ w) =
      star (fun i => star (v i) ⬝ᵥ u) ⬝ᵥ (fun i => star (v i) ⬝ᵥ w) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma psd_cs {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u w : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ w)‖ ^ 2 ≤ qf A u * qf A w := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have h1 := cs (fun i => star (v i) ⬝ᵥ u) (fun i => star (v i) ⬝ᵥ w)
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact h1

lemma qf_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) : 0 ≤ qf A u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact nsq_nonneg _

lemma qf_le_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) :
    qf A u ≤ A.trace.re * nsq u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  have htr : (∑ i, vecMulVec (v i) (star (v i))).trace.re = ∑ i, nsq (v i) := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ v i := by
      simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, star_dot_self, Complex.ofReal_re]
  rw [htr, Finset.sum_mul]
  unfold nsq
  refine Finset.sum_le_sum fun i _ => ?_
  have := cs (v i) u
  rw [← norm_pow] at this
  calc ‖star (v i) ⬝ᵥ u‖ ^ 2 ≤ nsq (v i) * nsq u := cs (v i) u
    _ = _ := rfl

lemma qf_smul (A : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) : qf A (c • x) = ‖c‖ ^ 2 * qf A x := by
  simp only [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.re_ofReal_mul]

lemma dot_conjT (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma psd_sq {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, qf A x ≤ b * nsq x) (x : ι → ℂ) : nsq (A *ᵥ x) ≤ b ^ 2 * nsq x := by
  have hN : nsq (A *ᵥ x) ^ 2 ≤ qf A (A *ᵥ x) * qf A x := by
    have h1 := psd_cs hA (A *ᵥ x) x
    rwa [star_dot_self, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 := h (A *ᵥ x)
  have h3 := h x
  have q0 := qf_nonneg hA x
  have n0 := nsq_nonneg (A *ᵥ x)
  rcases n0.lt_or_eq with hpos | hzero
  · have : nsq (A *ᵥ x) ≤ b * qf A x := by
      have := hN.trans (mul_le_mul_of_nonneg_right h2 q0)
      nlinarith
    nlinarith
  · rw [← hzero]; have := nsq_nonneg x; positivity


lemma nsq_mulVec_le_frob {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) (x : ι → ℂ) :
    nsq (M *ᵥ x) ≤ (∑ i, nsq (star (M i))) * nsq x := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := cs (star (M i)) x
  rw [star_star] at this
  exact this

lemma opNorm_bdd {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) :
    BddAbove ((fun x : ι → ℂ => Real.sqrt (∑ i, ‖(M *ᵥ x) i‖ ^ 2)) '' {x | ∑ j, ‖x j‖ ^ 2 ≤ 1}) := by
  refine ⟨Real.sqrt (∑ i, nsq (star (M i))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply Real.sqrt_le_sqrt
  have h := nsq_mulVec_le_frob M x
  have h0 : 0 ≤ ∑ i, nsq (star (M i)) := Finset.sum_nonneg fun i _ => nsq_nonneg _
  calc (∑ i, ‖(M *ᵥ x) i‖ ^ 2) = nsq (M *ᵥ x) := rfl
    _ ≤ _ := h
    _ ≤ (∑ i, nsq (star (M i))) * 1 := mul_le_mul_of_nonneg_left hx h0
    _ = _ := mul_one _

lemma opNorm_nonneg {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) : 0 ≤ opNorm M := by
  unfold opNorm
  refine le_trans ?_ (le_csSup (opNorm_bdd M) ⟨0, by simp, rfl⟩)
  exact Real.sqrt_nonneg _

lemma opNorm_le_of {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, nsq (M *ᵥ x) ≤ c ^ 2 * nsq x) : opNorm M ≤ c := by
  unfold opNorm
  apply csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩)
  rintro _ ⟨x, hx, rfl⟩
  calc Real.sqrt (∑ i, ‖(M *ᵥ x) i‖ ^ 2) ≤ Real.sqrt (c ^ 2 * 1) := by
        apply Real.sqrt_le_sqrt
        exact (h x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    _ = c := by rw [mul_one, Real.sqrt_sq hc]

lemma nsq_mulVec_le_opNorm {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) (x : ι → ℂ) :
    nsq (M *ᵥ x) ≤ opNorm M ^ 2 * nsq x := by
  rcases (nsq_nonneg x).lt_or_eq with hpos | hzero
  · set t := Real.sqrt (nsq x) with ht
    have tpos : 0 < t := Real.sqrt_pos.mpr hpos
    have htt : t ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)
    set y : ι → ℂ := ((t⁻¹ : ℝ) : ℂ) • x
    have hy : nsq y = 1 := by
      rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr tpos),
        inv_pow, htt, inv_mul_cancel₀ hpos.ne']
    have hle : Real.sqrt (nsq (M *ᵥ y)) ≤ opNorm M :=
      le_csSup (opNorm_bdd M) ⟨y, by show nsq y ≤ 1; rw [hy], rfl⟩
    have hMy : nsq (M *ᵥ y) = t⁻¹ ^ 2 * nsq (M *ᵥ x) := by
      rw [mulVec_smul, nsq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr tpos)]
    have h2 : nsq (M *ᵥ y) ≤ opNorm M ^ 2 := by
      have := Real.sqrt_le_sqrt (le_refl (nsq (M *ᵥ y)))
      calc nsq (M *ᵥ y) = Real.sqrt (nsq (M *ᵥ y)) ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
        _ ≤ opNorm M ^ 2 := by gcongr
    rw [hMy] at h2
    rw [← htt]
    have : nsq (M *ᵥ x) = t ^ 2 * (t⁻¹ ^ 2 * nsq (M *ᵥ x)) := by
      field_simp
    rw [this]
    nlinarith [sq_nonneg t]
  · have hx : x = 0 := nsq_eq_zero hzero.symm
    subst hx
    simp [nsq]

lemma abs_qf_le_opNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) : |qf A x| ≤ opNorm A * nsq x := by
  have h1 := cs x (A *ᵥ x)
  have h2 := nsq_mulVec_le_opNorm A x
  have h0 := opNorm_nonneg A
  have hn := nsq_nonneg x
  have h3 : ‖star x ⬝ᵥ (A *ᵥ x)‖ ^ 2 ≤ (opNorm A * nsq x) ^ 2 := by
    calc _ ≤ nsq x * nsq (A *ᵥ x) := h1
      _ ≤ nsq x * (opNorm A ^ 2 * nsq x) := mul_le_mul_of_nonneg_left h2 hn
      _ = _ := by ring
  have h4 : ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ opNorm A * nsq x :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  exact (Complex.abs_re_le_norm _).trans h4

open scoped MatrixOrder in
lemma nsq_mulVec_le_traceNorm [DecidableEq ι] (E : Matrix ι ι ℂ) (x : ι → ℂ) :
    nsq (E *ᵥ x) ≤ WildeQIT.traceNorm E ^ 2 * nsq x := by
  set S := CFC.sqrt (Eᴴ * E) with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hEE : (0 : Matrix ι ι ℂ) ≤ Eᴴ * E :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self E)
  have hSS : S * S = Eᴴ * E := CFC.sqrt_mul_sqrt_self _ hEE
  have htn : WildeQIT.traceNorm E = S.trace.re := rfl
  have hEx : nsq (E *ᵥ x) = nsq (S *ᵥ x) := by
    have e1 : ((nsq (E *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ ((Eᴴ * E) *ᵥ x) := by
      rw [← star_dot_self, ← mulVec_mulVec, dot_conjT]
    have e2 : ((nsq (S *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ ((S * S) *ᵥ x) := by
      rw [← star_dot_self, ← mulVec_mulVec]
      conv_rhs => rw [← hS.1.eq]
      rw [dot_conjT, hS.1.eq]
    rw [hSS] at e2
    exact_mod_cast e1.trans e2.symm
  rw [hEx, htn]
  have htr0 : 0 ≤ S.trace.re := by
    have := hS.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  exact psd_sq hS htr0 (fun y => qf_le_trace hS y) x

lemma opNorm_le_traceNorm [DecidableEq ι] (E : Matrix ι ι ℂ) :
    opNorm E ≤ WildeQIT.traceNorm E := by
  have h0 : 0 ≤ WildeQIT.traceNorm E := by
    have := nsq_mulVec_le_traceNorm E
    -- traceNorm is the trace of a PSD matrix
    open scoped MatrixOrder in
    have hS : (CFC.sqrt (Eᴴ * E)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact (Complex.nonneg_iff.mp hS.trace_nonneg).1
  exact opNorm_le_of E h0 (nsq_mulVec_le_traceNorm E)



lemma bessel {k : ℕ} (y : Fin k → ι → ℂ)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) (w : ι → ℂ) :
    ∑ j, ‖star (y j) ⬝ᵥ w‖ ^ 2 ≤ nsq w := by
  have hon : Orthonormal ℂ (fun j => (WithLp.toLp 2 (y j) : EuclideanSpace ℂ ι)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hy]
  have h := hon.sum_inner_products_le (x := (WithLp.toLp 2 w : EuclideanSpace ℂ ι))
    (s := Finset.univ)
  simp only [EuclideanSpace.inner_toLp_toLp] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.trans (le_of_eq rfl))
  rw [dotProduct_comm]

lemma trace_sum_vecMulVec {m : ℕ} (v : Fin m → ι → ℂ) :
    (∑ i, vecMulVec (v i) (star (v i))).trace.re = ∑ i, nsq (v i) := by
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ v i := by
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, star_dot_self, Complex.ofReal_re]

lemma sum_qf_le_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {k : ℕ} (y : Fin k → ι → ℂ)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) :
    ∑ j, qf A (y j) ≤ A.trace.re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  rw [trace_sum_vecMulVec]
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have := bessel y hy (v i)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
  rw [star_dotProduct, norm_star]

lemma qf_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) : qf (A - B) x = qf A x - qf B x := by
  simp only [qf, sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma qf_one [DecidableEq ι] (x : ι → ℂ) : qf (1 : Matrix ι ι ℂ) x = nsq x := by
  simp only [qf, one_mulVec, star_dot_self, Complex.ofReal_re]

lemma qf_conj (A Q : Matrix ι ι ℂ) (x : ι → ℂ) : qf (Qᴴ * A * Q) x = qf A (Q *ᵥ x) := by
  simp only [qf]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_conjT]

lemma nsq_proj [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) = qf P z := by
  have : qf P z = qf (Pᴴ * 1 * P) z := by rw [hPh, mul_one, hP]
  rw [this, qf_conj, qf_one]

lemma proj_contract [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) ≤ nsq z := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hP]; simp
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have h1 := nsq_proj hQ hQh z
  rw [qf_sub, qf_one, ← nsq_proj hP hPh] at h1
  linarith [nsq_nonneg ((1 - P) *ᵥ z)]

lemma top_core_unit {α : Type} [Fintype α] (σ σh : Matrix α α ℂ) (hσ : σ.PosSemidef) {γ : ℝ}
    (hγ : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y) {k : ℕ}
    (v : Fin k → α → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, σh *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : α → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (σh *ᵥ x)).re ≤ μ i * nsq x)
    (x : α → ℂ) (hx : ∀ j, star (v j) ⬝ᵥ x = 0) (hx1 : nsq x = 1) :
    qf σ x ≤ σ.trace.re / (k + 1) + 2 * γ := by
  let y : Fin (k + 1) → α → ℂ := Fin.snoc (α := fun _ => α → ℂ) v x
  have hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0 := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [y, Fin.snoc_last, if_true, star_dot_self, hx1]; simp
      | cast b =>
        simp only [y, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_ne_last b).symm, star_dotProduct, hx b, star_zero]
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        simp only [y, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_ne_last a), hx a]
      | cast b =>
        simp only [y, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hv a b
  have hsum := sum_qf_le_trace hσ y hy
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [y, Fin.snoc_castSucc, Fin.snoc_last] at hsum
  set t := qf σh x with ht
  have hnv : ∀ a, nsq (v a) = 1 := by
    intro a; have := hv a a; rw [if_pos rfl, star_dot_self] at this; exact_mod_cast this
  have hva : ∀ a, t - γ ≤ qf σ (v a) := by
    intro a
    have h1 : qf σh (v a) = μ a := by
      simp only [qf, hμ, dotProduct_smul, smul_eq_mul]
      rw [hv a a, if_pos rfl, mul_one, Complex.ofReal_re]
    have h2 : t ≤ μ a := by
      have := htop a x hx
      rw [hx1, mul_one] at this
      exact this
    have h3 := (abs_le.mp (hγ (v a))).1
    rw [hnv, mul_one] at h3
    linarith
  have hx2 := abs_le.mp (hγ x)
  rw [hx1, mul_one] at hx2
  have hlow : (k : ℝ) * (t - γ) ≤ ∑ a : Fin k, qf σ (v a) := by
    have := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin k))) => hva a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h4 : t - γ ≤ σ.trace.re / (k + 1) := by
    rw [le_div_iff₀ hk]; nlinarith
  linarith

lemma top_core {α : Type} [Fintype α] (σ σh : Matrix α α ℂ) (hσ : σ.PosSemidef) {γ : ℝ}
    (hγ : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y) {k : ℕ}
    (v : Fin k → α → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, σh *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : α → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (σh *ᵥ x)).re ≤ μ i * nsq x)
    (x : α → ℂ) (hx : ∀ j, star (v j) ⬝ᵥ x = 0) :
    qf σ x ≤ (σ.trace.re / (k + 1) + 2 * γ) * nsq x := by
  rcases (nsq_nonneg x).lt_or_eq with hpos | hzero
  · set t := Real.sqrt (nsq x)
    have tpos : 0 < t := Real.sqrt_pos.mpr hpos
    have htt : t ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)
    set x' : α → ℂ := ((t⁻¹ : ℝ) : ℂ) • x
    have hx'1 : nsq x' = 1 := by
      rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr tpos),
        inv_pow, htt, inv_mul_cancel₀ hpos.ne']
    have hx' : ∀ j, star (v j) ⬝ᵥ x' = 0 := by
      intro j; simp only [x', dotProduct_smul, hx j, smul_zero]
    have h := top_core_unit σ σh hσ hγ v μ hv hμ htop x' hx' hx'1
    have hxx : x = ((t : ℝ) : ℂ) • x' := by
      simp only [x', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ tpos.ne', Complex.ofReal_one,
        one_smul]
    calc qf σ x = t ^ 2 * qf σ x' := by
          conv_lhs => rw [hxx]
          rw [qf_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tpos]
      _ = qf σ x' * nsq x := by rw [htt, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (nsq_nonneg x)
  · have hx0 : x = 0 := nsq_eq_zero hzero.symm
    subst hx0
    simp [qf, nsq]

lemma mem_range_fix {P : Matrix ι ι ℂ} (hP : P * P = P) {v : ι → ℂ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨u, rfl⟩ := hv
  simp only [mulVecLin_apply, mulVec_mulVec, hP]

theorem lemma_3_2_core {α : Type} [Fintype α] [DecidableEq α] (σ σh : Matrix α α ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (hσh : σh.PosSemidef) (γ : ℝ)
    (hγ : opNorm (σ - σh) ≤ γ) (Λ : ℕ) (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan σh Λ W)
    (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) :
    (1 ≤ Λ → Λ < Fintype.card α →
      opNorm ((1 - PW) * σ * (1 - PW)) ≤ σ.trace.re / (Λ + 1) + 2 * γ ∧
        σ.trace.re / (Λ + 1) + 2 * γ ≤ 1 / (Λ + 1) + 2 * γ) ∧
    (Fintype.card α ≤ Λ → 1 - PW = 0 ∧ opNorm ((1 - PW) * σ * (1 - PW)) = 0) := by
  obtain ⟨v, μ, hv, hμ, hWeq, htop⟩ := hW
  have hγ0 : 0 ≤ γ := (opNorm_nonneg _).trans hγ
  have htr0 : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  have hγq : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y := by
    intro y; rw [← qf_sub]
    exact (abs_qf_le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hγ (nsq_nonneg y))
  have hvW : ∀ j, PW *ᵥ v j = v j := by
    intro j; apply mem_range_fix hPW; rw [hPWW, hWeq]; exact Submodule.subset_span ⟨j, rfl⟩
  set Q := 1 - PW with hQdef
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, conjTranspose_one, hPWh]
  have hQQ : Q * Q = Q := by rw [hQdef, sub_mul, mul_sub, mul_sub, hPW]; simp
  refine ⟨fun hΛ1 hΛ => ?_, fun hΛ => ?_⟩
  · have hk : min Λ (Fintype.card α) = Λ := min_eq_left hΛ.le
    have hb0 : 0 ≤ σ.trace.re / (Λ + 1) + 2 * γ := by positivity
    have hA : (Q * σ * Q).PosSemidef := by
      have := hσ.conjTranspose_mul_mul_same Q; rwa [hQh] at this
    refine ⟨?_, by gcongr⟩
    apply opNorm_le_of _ hb0
    apply psd_sq hA hb0
    intro z
    have e1 : qf (Q * σ * Q) z = qf σ (Q *ᵥ z) := by
      have := qf_conj σ Q z; rwa [hQh] at this
    have hperp : ∀ j, star (v j) ⬝ᵥ (Q *ᵥ z) = 0 := by
      intro j
      rw [← hQh, dot_conjT, hQdef, sub_mulVec, one_mulVec, hvW, sub_self, star_zero,
        zero_dotProduct]
    have h := top_core σ σh hσ hγq v μ hv hμ htop (Q *ᵥ z) hperp
    rw [hk] at h
    rw [e1]
    exact h.trans (mul_le_mul_of_nonneg_left (proj_contract hQQ hQh z) hb0)
  · have hk : min Λ (Fintype.card α) = Fintype.card α := min_eq_right hΛ
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrArg (fun w => star (v i) ⬝ᵥ w) hg
      simp only [dotProduct_sum, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct_zero] at this
      exact this
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
      apply hli.span_eq_top_of_card_eq_finrank'
      rw [Fintype.card_fin, hk, Module.finrank_fintype_fun_eq_card]
    have hPW1 : PW = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro z
      have hz : z ∈ LinearMap.range PW.mulVecLin := by rw [hPWW, hWeq, hspan]; trivial
      rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply]
      exact mem_range_fix hPW hz
    have hQ0 : Q = 0 := by rw [hQdef, hPW1, sub_self]
    refine ⟨hQ0, le_antisymm ?_ (opNorm_nonneg _)⟩
    rw [hQ0, zero_mul, zero_mul]
    apply opNorm_le_of _ le_rfl
    intro x; simp [nsq]



lemma dot_conjT' {κ : Type} [Fintype κ] (V : Matrix κ ι ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    star x ⬝ᵥ (Vᴴ *ᵥ y) = star (V *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma qf_conj' {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (V : Matrix κ ι ℂ) (x : ι → ℂ) :
    qf (Vᴴ * A * V) x = qf A (V *ᵥ x) := by
  simp only [qf]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_conjT']

lemma nsq_eq_qf {κ : Type} [Fintype κ] [DecidableEq κ] (V : Matrix κ ι ℂ) (x : ι → ℂ) :
    nsq (V *ᵥ x) = (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re := by
  rw [← mulVec_mulVec, dot_conjT', star_dot_self, Complex.ofReal_re]

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
lemma kron_mulVec (Q : Matrix α α ℂ) (φ : α × β → ℂ) :
    Matrix.kronecker Q (1 : Matrix β β ℂ) *ᵥ φ = fun p => ∑ a', Q p.1 a' * φ (a', p.2) := by
  funext p
  simp only [mulVec, dotProduct, kronecker, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma qf_tensor_le {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (c : α → ℂ) (w : β → ℂ) :
    qf ρ (fun p => c p.1 * w p.2) ≤ qf (WildeQIT.partialTraceRight ρ) c * nsq w := by
  let V : Matrix (α × β) β ℂ := Matrix.of fun p b => c p.1 * (if p.2 = b then 1 else 0)
  have hV : V *ᵥ w = fun p => c p.1 * w p.2 := by
    funext p
    simp only [V, mulVec, dotProduct, of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hpsd := hρ.conjTranspose_mul_mul_same V
  rw [← hV, ← qf_conj']
  refine (qf_le_trace hpsd w).trans (le_of_eq ?_)
  have hs : ∀ (p : Prop) [Decidable p] (z : ℂ), star (if p then z else 0) = if p then star z else 0 := by
    intros; split_ifs <;> simp
  simp only [qf, Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply, V, of_apply,
    WildeQIT.partialTraceRight, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type,
    hs, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, a']; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun i _ => by ring

lemma core_a {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (Q : Matrix α α ℂ)
    (hQ : Q * Q = Q) (hQh : Qᴴ = Q) {η : ℝ}
    (hη : ∀ z, qf (Q * WildeQIT.partialTraceRight ρ * Q) z ≤ η * nsq z)
    (φ : α × β → ℂ) (r : ℕ) (hr : (Matrix.of fun a b => φ (a, b)).rank ≤ r) :
    qf ρ (Matrix.kronecker Q (1 : Matrix β β ℂ) *ᵥ φ) ≤
      r * η * nsq (Matrix.kronecker Q (1 : Matrix β β ℂ) *ᵥ φ) := by
  set σ := WildeQIT.partialTraceRight ρ with hσ
  set ζ := Matrix.kronecker Q (1 : Matrix β β ℂ) *ᵥ φ with hζ
  set C : Matrix α β ℂ := Matrix.of fun a b => φ (a, b) with hC
  set Z : Matrix α β ℂ := Q * C with hZ
  have hζZ : ∀ a b, ζ (a, b) = Z a b := by
    intro a b; rw [hζ, kron_mulVec]; simp [Z, C, mul_apply]
  have hrZ : Z.rank ≤ r := (rank_mul_le_right Q C).trans hr
  have hG : (Zᴴ * Z).IsHermitian := isHermitian_conjTranspose_mul_self Z
  set e : β → β → ℂ := fun k => ⇑(hG.eigenvectorBasis k) with he
  have hon : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have := (orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have hcomp : ∀ b' b, ∑ k, e k b' * star (e k b) = if b' = b then 1 else 0 := by
    intro b' b
    have h := congrFun (congrFun (Unitary.coe_mul_star_self hG.eigenvectorUnitary) b') b
    simpa [mul_apply, star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, one_apply] using h
  set c : β → α → ℂ := fun k => Z *ᵥ e k with hc
  set x : β → α × β → ℂ := fun k p => c k p.1 * star (e k p.2) with hx
  have hdec : ζ = ∑ k, x k := by
    funext p
    obtain ⟨a, b⟩ := p
    rw [Finset.sum_apply, hζZ]
    simp only [x, c, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hcomp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hne : ∀ k, nsq (e k) = 1 := by
    intro k; have := hon k k; rw [if_pos rfl, star_dot_self] at this; exact_mod_cast this
  have hnc : ∀ k, nsq (c k) = hG.eigenvalues k := by
    intro k
    simp only [c]
    rw [nsq_eq_qf, hG.mulVec_eigenvectorBasis k, dotProduct_smul]
    have h := hon k k
    rw [if_pos rfl] at h
    change (hG.eigenvalues k • (star (e k) ⬝ᵥ e k)).re = _
    rw [h]; simp
  have htrZ : (Zᴴ * Z).trace.re = nsq ζ := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply, nsq,
      Fintype.sum_prod_type, hζZ, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hsumc : ∑ k, nsq (c k) = nsq ζ := by
    rw [← htrZ, hG.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [hnc]
  set M : β → ℝ := fun k => qf ρ (x k) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k => qf_nonneg hρ _
  have hQc : ∀ k, Q *ᵥ c k = c k := by
    intro k; simp only [c, Z, mulVec_mulVec]; rw [← Matrix.mul_assoc, hQ]
  have hMle : ∀ k, M k ≤ η * nsq (c k) := by
    intro k
    have h1 := qf_tensor_le hρ (c k) (star (e k))
    have h2 : nsq (star (e k)) = 1 := by
      rw [← hne k]; simp only [nsq, Pi.star_apply, norm_star]
    have h3 : qf σ (c k) = qf (Q * σ * Q) (c k) := by
      have := qf_conj σ Q (c k); rw [hQh, hQc] at this; exact this.symm
    simp only [M, x]
    rw [h2, mul_one, ← hσ, h3] at h1
    exact h1.trans (hη _)
  have hMz : ∀ k, hG.eigenvalues k = 0 → M k = 0 := by
    intro k hk
    have : c k = 0 := nsq_eq_zero (by rw [hnc, hk])
    simp only [M, x, this, Pi.zero_apply, zero_mul]
    have h0 : (fun _ : α × β => (0 : ℂ)) = 0 := rfl
    rw [h0]; simp [qf]
  -- expansion
  have hexp : qf ρ ζ ≤ (∑ k, Real.sqrt (M k)) ^ 2 := by
    rw [hdec]
    simp only [qf, star_sum, sum_dotProduct, mulVec_sum, dotProduct_sum, Complex.re_sum]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [← Real.sqrt_mul (hM0 k)]
    apply Real.le_sqrt_of_sq_le
    have := psd_cs hρ (x l) (x k)
    rw [mul_comm] at this
    exact this
  have hcs : (∑ k, Real.sqrt (M k)) ^ 2 ≤
      ((Finset.univ.filter fun k => hG.eigenvalues k ≠ 0).card : ℝ) * ∑ k, M k := by
    have h1 : ∑ k, Real.sqrt (M k) =
        ∑ k, (if hG.eigenvalues k ≠ 0 then (1 : ℝ) else 0) * Real.sqrt (M k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : hG.eigenvalues k = 0
      · rw [hMz k hk, Real.sqrt_zero, mul_zero]
      · rw [if_pos hk, one_mul]
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    congr 1
    · simp only [ite_pow, one_pow, ne_eq, zero_pow two_ne_zero]
      rw [Finset.sum_boole]
    · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hM0 k)
  have hcard : ((Finset.univ.filter fun k => hG.eigenvalues k ≠ 0).card : ℝ) ≤ r := by
    have : (Finset.univ.filter fun k => hG.eigenvalues k ≠ 0).card = Z.rank := by
      rw [← rank_conjTranspose_mul_self Z, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    rw [this]; exact_mod_cast hrZ
  have hsumM : ∑ k, M k ≤ η * nsq ζ := by
    rw [← hsumc, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hMle k
  have hsumM0 : 0 ≤ ∑ k, M k := Finset.sum_nonneg fun k _ => hM0 k
  calc qf ρ ζ ≤ _ := hexp
    _ ≤ _ := hcs
    _ ≤ (r : ℝ) * ∑ k, M k := mul_le_mul_of_nonneg_right hcard hsumM0
    _ ≤ (r : ℝ) * (η * nsq ζ) := mul_le_mul_of_nonneg_left hsumM (by positivity)
    _ = _ := by ring


lemma one_sub_proj {P : Matrix α α ℂ} (hP : P * P = P) (hPh : Pᴴ = P) :
    (1 - P) * (1 - P) = 1 - P ∧ (1 - P)ᴴ = 1 - P := by
  refine ⟨?_, by rw [conjTranspose_sub, conjTranspose_one, hPh]⟩
  rw [sub_mul, mul_sub, mul_sub, hP]; simp

lemma lemma_3_1_gen {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1)
    (φ : α × β → ℂ) (hφ : nsq φ ≤ 1) (r : ℕ) (hr : (Matrix.of fun a b => φ (a, b)).rank ≤ r)
    (P : Matrix α α ℂ) (hP : P * P = P) (hPh : Pᴴ = P) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ z, qf ((1 - P) * WildeQIT.partialTraceRight ρ * (1 - P)) z ≤ η * nsq z) :
    |expVal (Matrix.kronecker P (1 : Matrix β β ℂ) * ρ * Matrix.kronecker P 1) φ - expVal ρ φ| ≤
      2 * Real.sqrt (r * η) := by
  obtain ⟨hQQ, hQh⟩ := one_sub_proj hP hPh
  set Q := 1 - P with hQdef
  set K := Matrix.kronecker P (1 : Matrix β β ℂ) with hKdef
  set R := Matrix.kronecker Q (1 : Matrix β β ℂ) with hRdef
  have hKh : Kᴴ = K := by rw [hKdef]; unfold Matrix.kronecker; rw [conjTranspose_kronecker, hPh, conjTranspose_one]
  have hKK : K * K = K := by rw [hKdef]; unfold Matrix.kronecker; rw [← mul_kronecker_mul, hP, mul_one]
  have hRh : Rᴴ = R := by rw [hRdef]; unfold Matrix.kronecker; rw [conjTranspose_kronecker, hQh, conjTranspose_one]
  have hRR : R * R = R := by rw [hRdef]; unfold Matrix.kronecker; rw [← mul_kronecker_mul, hQQ, mul_one]
  have hsplit : φ = K *ᵥ φ + R *ᵥ φ := by
    rw [← add_mulVec, hKdef, hRdef]; unfold Matrix.kronecker; rw [← add_kronecker, hQdef, add_sub_cancel, one_kronecker_one,
      one_mulVec]
  set u := K *ᵥ φ with hu
  set v := R *ᵥ φ with hv
  have hv1 : nsq v ≤ 1 := (proj_contract hRR hRh φ).trans hφ
  have hu1 : nsq u ≤ 1 := (proj_contract hKK hKh φ).trans hφ
  have ha : qf ρ v ≤ r * η := by
    have h := core_a hρ Q hQQ hQh hη φ r hr
    rw [← hRdef, ← hv] at h
    refine h.trans ?_
    have : (0 : ℝ) ≤ r * η := by positivity
    calc (r : ℝ) * η * nsq v ≤ r * η * 1 := mul_le_mul_of_nonneg_left hv1 this
      _ = _ := mul_one _
  have htr0 : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have hq1 : ∀ y, nsq y ≤ 1 → qf ρ y ≤ 1 := by
    intro y hy
    refine (qf_le_trace hρ y).trans ?_
    calc ρ.trace.re * nsq y ≤ 1 * 1 := mul_le_mul htr hy (nsq_nonneg y) zero_le_one
      _ = 1 := one_mul 1
  have hqφ := hq1 φ hφ
  have hqu := hq1 u hu1
  have ha0 : 0 ≤ qf ρ v := qf_nonneg hρ v
  have hE1 : expVal (K * ρ * K) φ = qf ρ u := by
    have := qf_conj ρ K φ; rw [hKh] at this; exact this
  have hE2 : expVal ρ φ = qf ρ φ := rfl
  have hdiff : qf ρ φ - qf ρ u = (star φ ⬝ᵥ (ρ *ᵥ v) + star v ⬝ᵥ (ρ *ᵥ u)).re := by
    have e : qf ρ φ = (star (u + v) ⬝ᵥ (ρ *ᵥ (u + v))).re := by rw [← hsplit]; rfl
    have e2 : star φ ⬝ᵥ (ρ *ᵥ v) = star (u + v) ⬝ᵥ (ρ *ᵥ v) := by rw [← hsplit]
    rw [e, e2]
    simp only [qf, star_add, add_dotProduct, dotProduct_add, mulVec_add, Complex.add_re]
    ring
  have hA : ‖star φ ⬝ᵥ (ρ *ᵥ v)‖ ≤ Real.sqrt (qf ρ v) := by
    apply Real.le_sqrt_of_sq_le
    refine (psd_cs hρ φ v).trans ?_
    calc qf ρ φ * qf ρ v ≤ 1 * qf ρ v := mul_le_mul_of_nonneg_right hqφ ha0
      _ = _ := one_mul _
  have hB : ‖star v ⬝ᵥ (ρ *ᵥ u)‖ ≤ Real.sqrt (qf ρ v) := by
    apply Real.le_sqrt_of_sq_le
    refine (psd_cs hρ v u).trans ?_
    calc qf ρ v * qf ρ u ≤ qf ρ v * 1 := mul_le_mul_of_nonneg_left hqu ha0
      _ = _ := mul_one _
  rw [hE1, hE2, abs_sub_comm, hdiff]
  calc |(star φ ⬝ᵥ (ρ *ᵥ v) + star v ⬝ᵥ (ρ *ᵥ u)).re|
      ≤ ‖star φ ⬝ᵥ (ρ *ᵥ v) + star v ⬝ᵥ (ρ *ᵥ u)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖star φ ⬝ᵥ (ρ *ᵥ v)‖ + ‖star v ⬝ᵥ (ρ *ᵥ u)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (qf ρ v) + Real.sqrt (qf ρ v) := add_le_add hA hB
    _ ≤ 2 * Real.sqrt (r * η) := by
      have := Real.sqrt_le_sqrt ha
      linarith

lemma proj_mul_of_range {P PW : Matrix α α ℂ} (hP : P * P = P) (hPh : Pᴴ = P)
    (hPWh : PWᴴ = PW) (hle : LinearMap.range PW.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * PW = PW ∧ PW * P = PW := by
  have h1 : P * PW = PW := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro z
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
    exact mem_range_fix hP (hle ⟨z, rfl⟩)
  refine ⟨h1, ?_⟩
  have := congrArg conjTranspose h1
  rwa [conjTranspose_mul, hPh, hPWh] at this

theorem lemma_3_1_core
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1)
    (φ : α × β → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (r : ℕ)
    (hr : (Matrix.of fun a b => φ (a, b)).rank ≤ r)
    (W : Submodule ℂ (α → ℂ)) (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) (η : ℝ)
    (hη : opNorm ((1 - PW) * WildeQIT.partialTraceRight ρ * (1 - PW)) ≤ η) :
    |expVal (Matrix.kronecker PW (1 : Matrix β β ℂ) * ρ * Matrix.kronecker PW 1) φ - expVal ρ φ| ≤
        2 * Real.sqrt (r * η) ∧
      ∀ P : Matrix α α ℂ, P * P = P → Pᴴ = P → W ≤ LinearMap.range P.mulVecLin →
        |expVal (Matrix.kronecker P (1 : Matrix β β ℂ) * ρ * Matrix.kronecker P 1) φ - expVal ρ φ| ≤
          2 * Real.sqrt (r * η) := by
  have hη0 : 0 ≤ η := (opNorm_nonneg _).trans hη
  set σ := WildeQIT.partialTraceRight ρ with hσ
  have hηq : ∀ z, qf ((1 - PW) * σ * (1 - PW)) z ≤ η * nsq z := fun z =>
    (le_abs_self _).trans ((abs_qf_le_opNorm _ z).trans (mul_le_mul_of_nonneg_right hη (nsq_nonneg z)))
  refine ⟨lemma_3_1_gen hρ htr φ hφ r hr PW hPW hPWh hη0 hηq, fun P hP hPh hWP => ?_⟩
  obtain ⟨_, hPWP⟩ := proj_mul_of_range hP hPh hPWh (hPWW ▸ hWP)
  obtain ⟨hQQ, hQh⟩ := one_sub_proj hP hPh
  obtain ⟨hQ'Q', hQ'h⟩ := one_sub_proj hPW hPWh
  have hprod : (1 - PW) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPWP]; simp
  apply lemma_3_1_gen hρ htr φ hφ r hr P hP hPh hη0
  intro z
  have e1 : qf ((1 - P) * σ * (1 - P)) z = qf ((1 - PW) * σ * (1 - PW)) ((1 - P) *ᵥ z) := by
    have h1 := qf_conj σ (1 - P) z
    have h2 := qf_conj σ (1 - PW) ((1 - P) *ᵥ z)
    rw [hQh] at h1; rw [hQ'h] at h2
    rw [h1, h2, mulVec_mulVec, hprod]
  rw [e1]
  exact (hηq _).trans (mul_le_mul_of_nonneg_left (proj_contract hQQ hQh z) hη0)



lemma ptr_eq_sum (ρ : Matrix (α × β) (α × β) ℂ) :
    WildeQIT.partialTraceRight ρ = ∑ b : β,
      (Matrix.of fun (p : α × β) (a : α) => if p = (a, b) then (1 : ℂ) else 0)ᴴ * ρ *
        (Matrix.of fun (p : α × β) (a : α) => if p = (a, b) then (1 : ℂ) else 0) := by
  have hs : ∀ (p : Prop) [Decidable p], star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
    intros; split_ifs <;> simp
  ext a a'
  simp only [WildeQIT.partialTraceRight, of_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply, hs, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul]

lemma ptr_psd {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (WildeQIT.partialTraceRight ρ).PosSemidef := by
  rw [ptr_eq_sum]
  refine Finset.sum_induction _ (fun M : Matrix α α ℂ => M.PosSemidef) (fun A B hA hB => hA.add hB)
    PosSemidef.zero (fun b _ => hρ.conjTranspose_mul_mul_same _)

omit [DecidableEq α] [DecidableEq β] in
lemma ptr_trace (ρ : Matrix (α × β) (α × β) ℂ) :
    (WildeQIT.partialTraceRight ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, WildeQIT.partialTraceRight, of_apply,
    Fintype.sum_prod_type]

lemma topspan_proj {A : Matrix α α ℂ} {Λ : ℕ} {W : Submodule ℂ (α → ℂ)} (hW : IsTopSpan A Λ W) :
    ∃ PW : Matrix α α ℂ, PW * PW = PW ∧ PWᴴ = PW ∧ LinearMap.range PW.mulVecLin = W := by
  obtain ⟨v, μ, hv, -, hWeq, -⟩ := hW
  refine ⟨∑ j, vecMulVec (v j) (star (v j)), ?_, ?_, ?_⟩
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, vecMulVec (v i) (star (v i)) * vecMulVec (v j) (star (v j)) =
        if i = j then vecMulVec (v i) (star (v i)) else 0 := by
      intro j
      rw [vecMulVec_mul_vecMulVec, hv]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_vecMulVec, star_star]
  · have hmv : ∀ z, (∑ j, vecMulVec (v j) (star (v j))) *ᵥ z = ∑ j, (star (v j) ⬝ᵥ z) • v j := by
      intro z
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [vecMulVec_mulVec, op_smul_eq_smul]
    rw [hWeq]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [mulVecLin_apply, hmv]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨v j, ?_⟩
      rw [mulVecLin_apply, hmv]
      simp only [hv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem corollary_3_3_core
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1)
    (φ : α × β → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (r : ℕ)
    (hr : (Matrix.of fun a b => φ (a, b)).rank ≤ r)
    (σh : Matrix α α ℂ) (hσh : σh.PosSemidef) (γ : ℝ)
    (hγ : WildeQIT.traceNorm (WildeQIT.partialTraceRight ρ - σh) ≤ γ)
    (Λ : ℕ) (hΛ1 : 1 ≤ Λ) (hΛD : Λ ≤ Fintype.card α) (W : Submodule ℂ (α → ℂ))
    (hW : IsTopSpan σh Λ W) (P : Matrix α α ℂ) (hP : P * P = P) (hPh : Pᴴ = P)
    (hWP : W ≤ LinearMap.range P.mulVecLin) :
    |expVal (Matrix.kronecker P (1 : Matrix β β ℂ) * ρ * Matrix.kronecker P 1) φ - expVal ρ φ| ≤
      2 * Real.sqrt (r * (1 / (Λ + 1) + 2 * γ)) := by
  set σ := WildeQIT.partialTraceRight ρ with hσdef
  have hσ : σ.PosSemidef := ptr_psd hρ
  have hσtr : σ.trace.re ≤ 1 := by rw [hσdef, ptr_trace]; exact htr
  have hop : opNorm (σ - σh) ≤ γ := (opNorm_le_traceNorm _).trans hγ
  have hγ0 : 0 ≤ γ := (opNorm_nonneg _).trans hop
  obtain ⟨PW, hPW, hPWh, hPWW⟩ := topspan_proj hW
  have h32 := lemma_3_2_core σ σh hσ hσtr hσh γ hop Λ W hW PW hPW hPWh hPWW
  have hη : opNorm ((1 - PW) * σ * (1 - PW)) ≤ 1 / (Λ + 1) + 2 * γ := by
    rcases hΛD.lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := h32.1 hΛ1 hlt
      exact h1.trans h2
    · rw [(h32.2 heq.ge).2]; positivity
  exact (lemma_3_1_core ρ hρ htr φ hφ r hr W PW hPW hPWh hPWW _ hη).2 P hP hPh hWP

end AgnosticTNS.LA

open AgnosticTNS AgnosticTNS.LA

theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1)
    (φ : α × β → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (r : ℕ)
    (hr : (Matrix.of fun a b => φ (a, b)).rank ≤ r)
    (σh : Matrix α α ℂ) (hσh : σh.PosSemidef) (γ : ℝ)
    (hγ : WildeQIT.traceNorm (WildeQIT.partialTraceRight ρ - σh) ≤ γ)
    (Λ : ℕ) (hΛ1 : 1 ≤ Λ) (hΛD : Λ ≤ Fintype.card α) (W : Submodule ℂ (α → ℂ))
    (hW : IsTopSpan σh Λ W) (P : Matrix α α ℂ) (hP : P * P = P) (hPh : Pᴴ = P)
    (hWP : W ≤ LinearMap.range P.mulVecLin) :
    |expVal (Matrix.kronecker P (1 : Matrix β β ℂ) * ρ * Matrix.kronecker P 1) φ - expVal ρ φ| ≤
      2 * Real.sqrt (r * (1 / (Λ + 1) + 2 * γ)) := by
  exact corollary_3_3_core ρ hρ htr φ hφ r hr σh hσh γ hγ Λ hΛ1 hΛD W hW P hP hPh hWP
