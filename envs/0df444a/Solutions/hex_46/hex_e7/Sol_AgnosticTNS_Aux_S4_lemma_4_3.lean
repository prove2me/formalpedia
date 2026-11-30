-- Prove2me | solution 1 for AgnosticTNS.Aux.S4.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:11:24.677439+00:00
-- url     : https://prove2.me/submissions/a6d4f68b-f4b3-4426-bfa3-3de7a4eed816

import Mathlib
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.S4.L3

set_option linter.unusedSectionVars false

noncomputable def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

noncomputable def qf {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

variable {ι : Type} [Fintype ι]

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma star_dot_self (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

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

lemma qf_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) : 0 ≤ qf A u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact nsq_nonneg _

lemma dot_conjT (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma qf_one [DecidableEq ι] (x : ι → ℂ) : qf (1 : Matrix ι ι ℂ) x = nsq x := by
  simp only [qf, one_mulVec, star_dot_self, Complex.ofReal_re]

lemma bessel {κ : Type} [Fintype κ] [DecidableEq κ] (y : κ → ι → ℂ)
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

/-! ### projectors are contractions; trace bound -/

open scoped MatrixOrder in
lemma proj_le_one [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) :
    Pᴴ * P ≤ 1 := by
  rw [Matrix.le_iff, hPh, hP]
  have h : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub, hP]; simp
  rw [← h]; exact posSemidef_conjTranspose_mul_self _

lemma tr_proj_le [DecidableEq ι] (X : Matrix ι ι ℂ) {P : Matrix ι ι ℂ} (hP : P * P = P)
    (hPh : Pᴴ = P) : |(X * P).trace.re| ≤ WildeQIT.traceNorm X :=
  (Complex.abs_re_le_norm _).trans ((BenyOreshkov.AQEC.traceNorm_dual X).2 P (proj_le_one hP hPh))

/-! ### Ky Fan -/

lemma decomp (A : Matrix ι ι ℂ) (hA : Aᴴ = A) {k : ℕ} (v : Fin k → ι → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i) (x : ι → ℂ) :
    qf A x = ∑ i, μ i * ‖star (v i) ⬝ᵥ x‖ ^ 2 +
      qf A (x - ∑ i, (star (v i) ⬝ᵥ x) • v i) := by
  set c : Fin k → ℂ := fun i => star (v i) ⬝ᵥ x with hc
  set y : ι → ℂ := ∑ i, c i • v i with hy
  set z : ι → ℂ := x - y with hzdef
  have hz : ∀ j, star (v j) ⬝ᵥ z = 0 := by
    intro j
    simp only [hzdef, hy, dotProduct_sub, dotProduct_sum, dotProduct_smul, hv, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc, sub_self]
  have hz' : ∀ j, star z ⬝ᵥ v j = 0 := by
    intro j; rw [star_dotProduct, hz, star_zero]
  have hxyz : x = y + z := by simp [hzdef]
  have h1 : star y ⬝ᵥ (A *ᵥ z) = 0 := by
    rw [hy, star_sum, sum_dotProduct]
    apply Finset.sum_eq_zero; intro i _
    rw [star_smul, smul_dotProduct]
    have : star (v i) ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [← hA, dot_conjT, hμ, star_smul, smul_dotProduct, hz, smul_zero]
    rw [this, smul_zero]
  have h2 : star z ⬝ᵥ (A *ᵥ y) = 0 := by
    rw [hy, mulVec_sum, dotProduct_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [mulVec_smul, hμ, dotProduct_smul, dotProduct_smul, hz', smul_zero, smul_zero]
  have h3 : star y ⬝ᵥ (A *ᵥ y) = ∑ i, ((μ i : ℂ) * (star (c i) * c i)) := by
    rw [hy, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, smul_dotProduct, mulVec_sum, dotProduct_sum]
    simp only [mulVec_smul, hμ, smul_smul, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have e : qf A x = qf A (y + z) := by rw [← hxyz]
  rw [e]
  simp only [qf, star_add, add_dotProduct, mulVec_add, dotProduct_add, h1, h2, h3, add_zero,
    zero_add, Complex.add_re]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma kf_one [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : Aᴴ = A) {k : ℕ} (v : Fin k → ι → ℂ)
    (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : ι → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ i * ∑ a, ‖x a‖ ^ 2)
    (i0 : Fin k) (x : ι → ℂ) :
    qf A x ≤ ∑ i, μ i * ‖star (v i) ⬝ᵥ x‖ ^ 2 +
      μ i0 * (nsq x - ∑ i, ‖star (v i) ⬝ᵥ x‖ ^ 2) := by
  have d1 := decomp A hA v μ hv hμ x
  have d2 := decomp (1 : Matrix ι ι ℂ) conjTranspose_one v (fun _ => 1) hv
    (fun i => by simp) x
  rw [qf_one, qf_one] at d2
  simp only [one_mul] at d2
  set z := x - ∑ i, (star (v i) ⬝ᵥ x) • v i with hzdef
  have hz : ∀ j, star (v j) ⬝ᵥ z = 0 := by
    intro j
    simp only [hzdef, dotProduct_sub, dotProduct_sum, dotProduct_smul, hv, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have ht : qf A z ≤ μ i0 * nsq z := htop i0 z hz
  rw [d1]
  have : nsq z = nsq x - ∑ i, ‖star (v i) ⬝ᵥ x‖ ^ 2 := by linarith
  rw [← this]; linarith

lemma kyfan [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) {k : ℕ} (v : Fin k → ι → ℂ)
    (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : ι → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ i * ∑ a, ‖x a‖ ^ 2)
    {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι → ℂ)
    (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0)
    (hcard : Fintype.card κ ≤ k) :
    ∑ j, qf A (f j) ≤ ∑ i, μ i := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    simp
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ μ hne
  have hnv : ∀ i, nsq (v i) = 1 := by
    intro i
    have := hv i i
    rw [star_dot_self, if_pos rfl] at this
    exact_mod_cast this
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    have h := qf_nonneg hA (v i)
    have : qf A (v i) = μ i := by
      simp only [qf, hμ, dotProduct_smul, star_dot_self, hnv, smul_eq_mul, Complex.ofReal_one,
        mul_one, Complex.ofReal_re]
    linarith
  have hnf : ∀ j, nsq (f j) = 1 := by
    intro j
    have := hf j j
    rw [star_dot_self, if_pos rfl] at this
    exact_mod_cast this
  set a : Fin k → κ → ℝ := fun i j => ‖star (v i) ⬝ᵥ f j‖ ^ 2 with ha
  have hB : ∀ i, ∑ j, a i j ≤ 1 := by
    intro i
    have := bessel f hf (v i)
    rw [hnv] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
    simp only [ha]; rw [star_dotProduct, norm_star]
  have hj : ∀ j, qf A (f j) ≤ ∑ i, μ i * a i j + μ i0 * (1 - ∑ i, a i j) := by
    intro j
    have := kf_one A hA.1 v μ hv hμ htop i0 (f j)
    rw [hnf] at this; exact this
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  refine hsum.trans ?_
  set B : Fin k → ℝ := fun i => ∑ j, a i j with hBdef
  have e1 : ∑ j, (∑ i, μ i * a i j + μ i0 * (1 - ∑ i, a i j)) =
      ∑ i, μ i * B i + μ i0 * ((Fintype.card κ : ℝ) - ∑ i, B i) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun j i => a i j)]
    simp only [hBdef, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [e1]
  have e2 : ∑ i, μ i - (∑ i, μ i * B i + μ i0 * ((Fintype.card κ : ℝ) - ∑ i, B i)) =
      ∑ i, (μ i - μ i0) * (1 - B i) + μ i0 * ((k : ℝ) - Fintype.card κ) := by
    have : ∑ i, (μ i - μ i0) * (1 - B i) =
        ∑ i, μ i - ∑ i, μ i * B i - μ i0 * k + μ i0 * ∑ i, B i := by
      simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this]; ring
  have h3 : 0 ≤ ∑ i, (μ i - μ i0) * (1 - B i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hi0 i (Finset.mem_univ _)])
      (by linarith [hB i])
  have h4 : 0 ≤ μ i0 * ((k : ℝ) - Fintype.card κ) :=
    mul_nonneg (hμ0 i0) (by have : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcard
                            linarith)
  linarith


/-! ### projector algebra -/

lemma tr_mul_vecMulVec (X : Matrix ι ι ℂ) (u : ι → ℂ) :
    (X * vecMulVec u (star u)).trace = star u ⬝ᵥ (X *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma proj_sum [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι → ℂ)
    (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) (s : Finset κ) :
    (∑ j ∈ s, vecMulVec (f j) (star (f j))) * (∑ j ∈ s, vecMulVec (f j) (star (f j))) =
      ∑ j ∈ s, vecMulVec (f j) (star (f j)) ∧
    (∑ j ∈ s, vecMulVec (f j) (star (f j)))ᴴ = ∑ j ∈ s, vecMulVec (f j) (star (f j)) := by
  constructor
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : ∀ j, vecMulVec (f i) (star (f i)) * vecMulVec (f j) (star (f j)) =
        if i = j then vecMulVec (f i) (star (f i)) else 0 := by
      intro j
      rw [vecMulVec_mul_vecMulVec, hf]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [this, Finset.sum_ite_eq, hi, if_true]
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_vecMulVec, star_star]

lemma mem_range_fix {P : Matrix ι ι ℂ} (hP : P * P = P) {v : ι → ℂ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨u, rfl⟩ := hv
  simp only [mulVecLin_apply, mulVec_mulVec, hP]

lemma proj_mul_of_range [DecidableEq ι] {P PW : Matrix ι ι ℂ} (hP : P * P = P)
    (hle : LinearMap.range PW.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * PW = PW := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro z
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
  exact mem_range_fix hP (hle ⟨z, rfl⟩)

lemma range_sum_vecMulVec {k : ℕ} (v : Fin k → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    LinearMap.range (∑ j, vecMulVec (v j) (star (v j))).mulVecLin =
      Submodule.span ℂ (Set.range v) := by
  have hmv : ∀ z, (∑ j, vecMulVec (v j) (star (v j))) *ᵥ z = ∑ j, (star (v j) ⬝ᵥ z) • v j := by
    intro z
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul]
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

/-- the orthogonal projector onto `span v` is `∑ v v*` -/
lemma proj_eq_sum [DecidableEq ι] {k : ℕ} (v : Fin k → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (PW : Matrix ι ι ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = Submodule.span ℂ (Set.range v)) :
    PW = ∑ j, vecMulVec (v j) (star (v j)) := by
  obtain ⟨h0, h0h⟩ := proj_sum v hv Finset.univ
  set P0 := ∑ j, vecMulVec (v j) (star (v j))
  have hr0 := range_sum_vecMulVec v hv
  have e1 : P0 * PW = PW := proj_mul_of_range h0 (by rw [hr0, hPWW])
  have e2 : PW * P0 = P0 := proj_mul_of_range hPW (by rw [hr0, hPWW])
  have e3 : PW * P0 = PW := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul, h0h, hPWh] at this
  rw [← e3, e2]

end AgnosticTNS.Aux.S4.L3


open AgnosticTNS
open AgnosticTNS.Aux.S4.L3 in
theorem solution {α : Type} [Fintype α] [DecidableEq α] (τ τh : Matrix α α ℂ)
    (hτ : τ.PosSemidef) (hτh : τh.PosSemidef) (r : ℕ) (η : ℝ)
    (hrank : τ.rank ≤ r) (hη : WildeQIT.traceNorm (τ - τh) ≤ η)
    (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan τh r W)
    (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) :
    ((1 - PW) * τ).trace.re ≤ 2 * η := by
  obtain ⟨v, μ, hv, hμ, hWeq, htop⟩ := hW
  have hPW0 := proj_eq_sum v hv PW hPW hPWh (hPWW.trans hWeq)
  -- eigenbasis of τ
  set hH := hτ.1
  set f : α → α → ℂ := fun j => ⇑(hH.eigenvectorBasis j) with hfdef
  set U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0 := by
    intro i j
    have : star (f i) ⬝ᵥ f j = (star U * U) i j := by
      simp only [mul_apply, star_apply, dotProduct, Pi.star_apply]; rfl
    rw [this, hU1, one_apply]
  have hcomp : ∑ j, vecMulVec (f j) (star (f j)) = 1 := by
    rw [← hU2]; ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, mul_apply, star_apply, Pi.star_apply]; rfl
  have hker : ∀ j, hH.eigenvalues j = 0 → τ *ᵥ f j = 0 := by
    intro j hj
    have := hH.mulVec_eigenvectorBasis j
    rw [hj, zero_smul] at this; exact this
  -- trace of τh in the eigenbasis of τ
  have htrh : τh.trace = ∑ j, star (f j) ⬝ᵥ (τh *ᵥ f j) := by
    have : τh.trace = (τh * ∑ j, vecMulVec (f j) (star (f j))).trace := by
      rw [hcomp, Matrix.mul_one]
    rw [this, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => tr_mul_vecMulVec _ _
  set Nc := Finset.univ.filter (fun j => hH.eigenvalues j = 0) with hNc
  set Pc := ∑ j ∈ Nc, vecMulVec (f j) (star (f j)) with hPc
  obtain ⟨hPc1, hPc2⟩ := proj_sum f hf Nc
  set E := τ - τh with hE
  have hEPc : (E * Pc).trace = - ∑ j ∈ Nc, star (f j) ⬝ᵥ (τh *ᵥ f j) := by
    rw [hPc, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tr_mul_vecMulVec, hE, sub_mulVec, hker j (Finset.mem_filter.mp hj).2, zero_sub,
      dotProduct_neg]
  have hc : ∑ j ∈ Nc, qf τh (f j) ≤ η := by
    have h1 := tr_proj_le E hPc1 hPc2
    rw [hEPc, Complex.neg_re, Complex.re_sum, abs_neg] at h1
    have : ∑ j ∈ Nc, qf τh (f j) ≤ |∑ j ∈ Nc, (star (f j) ⬝ᵥ (τh *ᵥ f j)).re| := le_abs_self _
    exact this.trans (h1.trans hη)
  -- Ky Fan on the support of τ
  set κ := {j // hH.eigenvalues j ≠ 0}
  have hcardκ : Fintype.card κ ≤ min r (Fintype.card α) := by
    refine le_min ?_ (Fintype.card_subtype_le _)
    rw [← hH.rank_eq_card_non_zero_eigs]; exact hrank
  have hkf := kyfan τh hτh v μ hv hμ htop (fun j : κ => f j.1)
    (fun i j => by
      rw [hf]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Subtype.ext h1) h2
      · exact absurd (congrArg Subtype.val h2) h1
      · rfl) hcardκ
  have hsplit : τh.trace.re = ∑ j : κ, qf τh (f j.1) + ∑ j ∈ Nc, qf τh (f j) := by
    rw [htrh, Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => hH.eigenvalues j ≠ 0)]
    congr 1
    · rw [Finset.sum_subtype (p := fun j => hH.eigenvalues j ≠ 0) _ (fun j => by simp)]; rfl
    · rw [hNc]; congr 1; ext j; simp
  -- trace of PW τh
  have hPWtr : (τh * PW).trace.re = ∑ i, μ i := by
    rw [hPW0, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : star (v i) ⬝ᵥ v i = 1 := by rw [hv, if_pos rfl]
    rw [tr_mul_vecMulVec, hμ, dotProduct_smul, hn, smul_eq_mul, mul_one, Complex.ofReal_re]
  -- assemble
  have hQ1 : (1 - PW) * (1 - PW) = 1 - PW := by rw [sub_mul, mul_sub, mul_sub, hPW]; simp
  have hQ2 : (1 - PW)ᴴ = 1 - PW := by rw [conjTranspose_sub, conjTranspose_one, hPWh]
  have hb : ((1 - PW) * E).trace.re ≤ η := by
    rw [Matrix.trace_mul_comm]
    exact (le_abs_self _).trans ((tr_proj_le E hQ1 hQ2).trans hη)
  have ha : ((1 - PW) * τh).trace.re = τh.trace.re - (τh * PW).trace.re := by
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm PW]
  have e : (1 - PW) * τ = (1 - PW) * τh + (1 - PW) * E := by rw [hE, ← mul_add]; abel_nf
  rw [e, Matrix.trace_add, Complex.add_re, ha, hPWtr]
  linarith
