-- Prove2me | solution 1 for SingularityLab.MatrixODE.matrix_budget_focusing
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:44:30.679068+00:00
-- url     : https://prove2.me/submissions/5c4e2687-b4a1-4b25-9330-bdc94bd1df57

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_40.hex_71.Thm_SingularityLab_MatrixODE_HasMDerivAt_det
import Theorems.hex_cd.hex_e1.Thm_SingularityLab_MatrixODE_HasMDerivAt_inv
import Theorems.hex_ec.hex_a6.Thm_SingularityLab_MatrixODE_trace_sq_eq
import Theorems.hex_b7.hex_c7.Thm_SingularityLab_Scalar_budget_no_positive

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}







private theorem sub (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s - B s) (A' - B') t := fun i j => by
  exact (hA i j).fun_sub (hB i j)



private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1

private theorem transpose (hA : HasMDerivAt A A' t) : HasMDerivAt (fun s => (A s)ᵀ) A'ᵀ t :=
  fun i j => hA j i

private theorem trace (hA : HasMDerivAt A A' t) : HasDerivAt (fun s => (A s).trace) A'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ => hA i i

private theorem continuousAt (hA : HasMDerivAt A A' t) (i j : n) : ContinuousAt (fun s => A s i j) t :=
  (hA i j).continuousAt













end HasMDerivAt

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}









private theorem frobSq_nonneg (S : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _



variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

private theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h



/-- **Matrix Riccati equation** on the branch `det A ≠ 0`. -/
private theorem riccati (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => expTensor (A s) (P s))
      (-K t - expTensor (A t) (P t) * expTensor (A t) (P t)) t := by
  have h := hP.mul (hA.inv hdet)
  have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  refine h.congr_deriv ?_
  simp only [expTensor, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hAA, Matrix.mul_one]
  abel

/-- The Wronskian has zero derivative when `K` is symmetric. -/
private theorem wronskian_hasMDerivAt (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hK : (K t)ᵀ = K t) :
    HasMDerivAt (fun s => wronskian (A s) (P s)) 0 t := by
  have h := (hA.transpose.mul hP).sub (hP.transpose.mul hA)
  refine h.congr_deriv ?_
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, hK, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

/-- **Wronskian conservation** on an open connected parameter set. -/
private theorem wronskian_const {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) :
    wronskian (A s) (P s) = wronskian (A u) (P u) := by
  ext i j
  have hd : ∀ r ∈ S, HasDerivAt (fun r => wronskian (A r) (P r) i j) 0 r := fun r hr => by
    simpa using wronskian_hasMDerivAt (hA r hr) (hP r hr) (hK r hr) i j
  exact hSo.is_const_of_deriv_eq_zero hSc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hu

/-- Zero Wronskian makes the expansion tensor symmetric. -/
private theorem B_symm {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ} (hW : wronskian A₀ P₀ = 0) (hdet : A₀.det ≠ 0) :
    (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀ := by
  have hu : IsUnit A₀.det := isUnit_iff_ne_zero.2 hdet
  have h1 : A₀ᵀ * P₀ = P₀ᵀ * A₀ := sub_eq_zero.1 hW
  have h2 : P₀ᵀ = A₀ᵀ * P₀ * A₀⁻¹ := by
    rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hu' : IsUnit A₀ᵀ.det := by rwa [Matrix.det_transpose]
  simp only [expTensor, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]





/-- **Raychaudhuri identity (matrix layer)**: on the branch `det A ≠ 0` with `Bᵀ = B`,
`θ' = −θ²/d − ‖Σ‖²_F − tr K`. -/
private theorem raychaudhuri (hd : (d : ℝ) ≠ 0) (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) :
    HasDerivAt (fun s => theta (A s) (P s))
      (-(theta (A t) (P t) ^ 2 / d) - frobSq (shear (A t) (P t)) - (K t).trace) t := by
  have h : HasDerivAt (fun s => theta (A s) (P s))
      (-K t - expTensor (A t) (P t) * expTensor (A t) (P t)).trace t := (riccati hA hP hdet).trace
  refine h.congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_neg, trace_sq_eq hd hB]
  ring









end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set

variable {d : ℕ}





variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}

private theorem amplitude_pos : 0 < amplitude d A t₀ t := Real.exp_pos _

private theorem amplitude_self (h0 : (A t₀).det ≠ 0) : amplitude d A t₀ t₀ = 1 := by
  simp [amplitude, detRatio, div_self h0]





/-- `(det A)' = det A · θ` (Jacobi's formula on the branch `det A ≠ 0`). -/
private theorem hasDerivAt_det_theta (hA : HasMDerivAt A (P t) t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A t).det * theta (A t) (P t)) t := by
  refine hA.det.congr_deriv ?_
  have hadj : (A t).adjugate = (A t).det • (A t)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, theta, expTensor,
    Matrix.trace_mul_comm]

/-- **`W' = W θ / d`** on the branch `r > 0`. -/
private theorem hasDerivAt_amplitude (hA : HasMDerivAt A (P t) t) (h0 : (A t₀).det ≠ 0)
    (hr : 0 < detRatio A t₀ t) :
    HasDerivAt (amplitude d A t₀) (amplitude d A t₀ t * theta (A t) (P t) / d) t := by
  have hdet : (A t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hr
  have hratio : HasDerivAt (fun s => detRatio A t₀ s)
      ((A t).det * theta (A t) (P t) / (A t₀).det) t :=
    (hasDerivAt_det_theta hA hdet).div_const _
  have hlog := hratio.log hr.ne'
  have hexp := (hlog.div_const (d : ℝ)).exp
  refine hexp.congr_deriv ?_
  simp only [amplitude, detRatio] at *
  field_simp



/-- **Second derivative of the amplitude**: `(W θ/d)' = −(tr K + ‖Σ‖²_F) W / d`. -/
private theorem hasDerivAt_amplitude_deriv (hd : d ≠ 0) (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (h0 : (A t₀).det ≠ 0) (hr : 0 < detRatio A t₀ t)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) :
    HasDerivAt (fun s => amplitude d A t₀ s * theta (A s) (P s) / d)
      (-((K t).trace + frobSq (shear (A t) (P t))) * amplitude d A t₀ t / d) t := by
  have hdet : (A t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hr
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h1 := hasDerivAt_amplitude (d := d) hA h0 hr
  have h2 := raychaudhuri hd' hA hP hdet hB
  refine ((h1.mul h2).div_const (d : ℝ)).congr_deriv ?_
  field_simp
  ring

/-- Continuity of `‖Σ‖²_F` along the branch (from the Riccati derivative of `B`). -/
private theorem continuousAt_frobSq_shear {X : Matrix (Fin d) (Fin d) ℝ}
    (hB : HasMDerivAt (fun s => expTensor (A s) (P s)) X t) :
    ContinuousAt (fun s => frobSq (shear (A s) (P s))) t := by
  have hBc : ∀ i j, ContinuousAt (fun s => expTensor (A s) (P s) i j) t := hB.continuousAt
  have hθc : ContinuousAt (fun s => theta (A s) (P s)) t := hB.trace.continuousAt
  simp only [frobSq, shear, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((hBc i j).sub ((hθc.div_const _).mul continuousAt_const)).pow 2

/-- **Budget focusing for Jacobi matrix systems** (matrix layer; `K` symmetric, arbitrary).
If `A(t₀)` is invertible with zero Wronskian, `θ(t₀) = −dκ`, `tr K ≥ −d a` on `[t₀,t₁]` and the
budget conditions hold, then `det A` vanishes somewhere in `(t₀, t₁]`. -/
private theorem __p2m_sourceProof_f1ab8eee1288b7c3 {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {t₁ κ : ℝ} {a : ℝ → ℝ} (hd : 0 < d) (hsub : Icc t₀ t₁ ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ContinuousOn (fun t => (K t).trace) (Icc t₀ t₁))
    (h0 : (A t₀).det ≠ 0) (hW0 : wronskian (A t₀) (P t₀) = 0)
    (hθ0 : theta (A t₀) (P t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ (K t).trace)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (A t).det = 0 := by
  by_contra hno
  push Not at hno
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hT : t₀ < t₁ := by
    by_contra h
    push Not at h
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hT.le⟩
  have hdet : ∀ t ∈ Icc t₀ t₁, (A t).det ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact h0
    · exact hno t ⟨h, ht.2⟩
  -- the determinant ratio stays positive (intermediate value theorem)
  have hrc : ContinuousOn (fun t => detRatio A t₀ t) (Icc t₀ t₁) := fun t ht =>
    ((hA t (hsub ht)).det.continuousAt.div_const _).continuousWithinAt
  have hr : ∀ t ∈ Icc t₀ t₁, 0 < detRatio A t₀ t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨c, hc, hc0⟩ : (0 : ℝ) ∈ (fun t => detRatio A t₀ t) '' Icc t₀ t :=
      intermediate_value_Icc' ht.1 (hrc.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hle, by simp [detRatio, div_self h0]⟩
    have hcI : c ∈ Icc t₀ t₁ := ⟨hc.1, hc.2.trans ht.2⟩
    exact hdet c hcI (by simpa [detRatio, h0] using hc0)
  -- zero Wronskian everywhere, hence symmetric `B`
  have hWr : ∀ t ∈ Icc t₀ t₁, wronskian (A t) (P t) = 0 := fun t ht => by
    rw [wronskian_const hSo hSc hA hP hK (hsub ht) (hsub ht₀), hW0]
  have hB : ∀ t ∈ Icc t₀ t₁, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) :=
    fun t ht => B_symm (hWr t ht) (hdet t ht)
  set W := amplitude d A t₀
  set W' : ℝ → ℝ := fun s => amplitude d A t₀ s * theta (A s) (P s) / d
  set W'' : ℝ → ℝ := fun s =>
    -((K s).trace + frobSq (shear (A s) (P s))) * amplitude d A t₀ s / d
  have hWd : ∀ t ∈ Icc t₀ t₁, HasDerivAt W (W' t) t := fun t ht =>
    hasDerivAt_amplitude (hA t (hsub ht)) h0 (hr t ht)
  have hW'd : ∀ t ∈ Icc t₀ t₁, HasDerivAt W' (W'' t) t := fun t ht =>
    hasDerivAt_amplitude_deriv hd.ne' (hA t (hsub ht)) (hP t (hsub ht)) h0 (hr t ht) (hB t ht)
  have hW''c : ContinuousOn W'' (Icc t₀ t₁) := by
    intro t ht
    have hσ := continuousAt_frobSq_shear (riccati (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht))
    refine ContinuousWithinAt.div_const ?_ _
    exact ((hKc t ht).add hσ.continuousWithinAt).neg.mul (hWd t ht).continuousAt.continuousWithinAt
  have hcmp : ∀ t ∈ Icc t₀ t₁, W'' t ≤ a t * W t := by
    intro t ht
    have hσ := frobSq_nonneg (shear (A t) (P t))
    have hWp : 0 < W t := amplitude_pos
    have h1 : -((K t).trace + frobSq (shear (A t) (P t))) ≤ d * a t := by
      linarith [hRic t ht]
    show -((K t).trace + frobSq (shear (A t) (P t))) * W t / d ≤ a t * W t
    rw [div_le_iff₀ hdpos]
    nlinarith
  refine Scalar.budget_no_positive (W := W) (W' := W') (W'' := W'')
    (fun t ht => (hWd t ht).hasDerivWithinAt) (fun t ht => (hW'd t ht).hasDerivWithinAt) hW''c
    ha_cont ha_nonneg (amplitude_self h0) ?_ hcmp hbudget hlen (fun _ _ => amplitude_pos)
  show amplitude d A t₀ t₀ * theta (A t₀) (P t₀) / d = -κ
  rw [amplitude_self h0, hθ0]
  field_simp

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_f1ab8eee1288b7c3) := @SingularityLab.MatrixODE.__p2m_sourceProof_f1ab8eee1288b7c3
