-- Prove2me | solution 1 for AgnosticTNS.Aux.P310.discarded_subspace_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:47.665699+00:00
-- url     : https://prove2.me/submissions/83498d40-266e-44d7-82af-4b3d19845947

import Mathlib
import Definitions.hex_e0.hex_e7.Def_AgnosticTNS_expVal
import Definitions.hex_61.hex_0b.Def_AgnosticTNS_opNorm
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P310pf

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


open scoped Matrix.Norms.L2Operator

lemma nsq_eq (x : ι → ℂ) : nsq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rfl

lemma opNorm_eq [DecidableEq ι] (M : Matrix ι ι ℂ) : opNorm M = ‖M‖ := by
  apply le_antisymm
  · apply opNorm_le_of M (norm_nonneg _)
    intro x
    rw [nsq_eq, nsq_eq, ← mul_pow]
    have := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  · rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg M)
    intro x
    have h := nsq_mulVec_le_opNorm M (WithLp.ofLp x)
    rw [nsq_eq, nsq_eq, ← mul_pow] at h
    have h' := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg M) (norm_nonneg _))
      (by norm_num : (2:ℕ) ≠ 0)).1 h
    exact h'

theorem discard_bound [DecidableEq ι] (σ Q0 Q1 : Matrix ι ι ℂ) (Λ : ℕ) (γ ν ξ : ℝ)
    (hσ : opNorm σ ≤ 1) (hQ0 : opNorm Q0 ≤ 1) (hQ1 : opNorm Q1 ≤ 1)
    (hQ : opNorm (Q1 - Q0) ≤ 2 * ξ)
    (h0 : opNorm (Q0 * σ * Q0) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν))
    (hν : ν ≤ γ / 8) (hξ : ξ ≤ γ / 8) :
    opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) + 4 * ξ ∧
      opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * γ := by
  rw [opNorm_eq] at *
  have e : Q1 * σ * Q1 = Q0 * σ * Q0 + ((Q1 - Q0) * σ * Q1 + Q0 * σ * (Q1 - Q0)) := by
    simp only [sub_mul, mul_sub]; abel
  have hξ0 : 0 ≤ ξ := by
    have := norm_nonneg (Q1 - Q0); linarith
  have hd : ‖(Q1 - Q0) * σ * Q1 + Q0 * σ * (Q1 - Q0)‖ ≤ 4 * ξ := by
    have a1 : ‖(Q1 - Q0) * σ * Q1‖ ≤ 2 * ξ := by
      calc ‖(Q1 - Q0) * σ * Q1‖ ≤ ‖Q1 - Q0‖ * ‖σ‖ * ‖Q1‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 2 * ξ * 1 * 1 := by gcongr
        _ = 2 * ξ := by ring
    have a2 : ‖Q0 * σ * (Q1 - Q0)‖ ≤ 2 * ξ := by
      calc ‖Q0 * σ * (Q1 - Q0)‖ ≤ ‖Q0‖ * ‖σ‖ * ‖Q1 - Q0‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * 1 * (2 * ξ) := by gcongr
        _ = 2 * ξ := by ring
    calc _ ≤ ‖(Q1 - Q0) * σ * Q1‖ + ‖Q0 * σ * (Q1 - Q0)‖ := norm_add_le _ _
      _ ≤ 4 * ξ := by linarith
  have h1 : ‖Q1 * σ * Q1‖ ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) + 4 * ξ := by
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  exact ⟨h1, by linarith⟩

end AgnosticTNS.P310pf

open AgnosticTNS AgnosticTNS.P310pf in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ Q0 Q1 : Matrix ι ι ℂ) (Λ : ℕ) (γ ν ξ : ℝ)
    (hσ : opNorm σ ≤ 1) (hQ0 : opNorm Q0 ≤ 1) (hQ1 : opNorm Q1 ≤ 1)
    (hQ : opNorm (Q1 - Q0) ≤ 2 * ξ)
    (h0 : opNorm (Q0 * σ * Q0) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν))
    (hν : ν ≤ γ / 8) (hξ : ξ ≤ γ / 8) :
    opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) + 4 * ξ ∧
      opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * γ :=
  discard_bound σ Q0 Q1 Λ γ ν ξ hσ hQ0 hQ1 hQ h0 hν hξ
