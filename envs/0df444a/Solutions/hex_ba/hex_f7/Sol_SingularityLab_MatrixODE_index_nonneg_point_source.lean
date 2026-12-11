-- Prove2me | solution 1 for SingularityLab.MatrixODE.index_nonneg_point_source
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:46:57.061424+00:00
-- url     : https://prove2.me/submissions/f0418dcc-1c80-4490-bd06-67da5dbe6c51

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_2a.hex_ee.Thm_SingularityLab_MatrixODE_index_eq_picone
import Theorems.hex_87.hex_db.Thm_SingularityLab_MatrixODE_tendsto_q_point_source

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

















end HasMDerivAt

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

private theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h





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















end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}



private theorem HasVDerivAt.continuousAt (hV : HasVDerivAt V V' t) : ContinuousAt V t :=
  continuousAt_pi.2 fun i => (hV i).continuousAt



private theorem continuousAt_mulVec {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ContinuousAt M t)
    (hv : ContinuousAt V t) : ContinuousAt (fun s => M s *ᵥ V s) t :=
  ((continuous_fst.matrix_mulVec continuous_snd).continuousAt).comp
    (f := fun s => (M s, V s)) (hM.prodMk hv)

private theorem continuousAt_dot (hv : ContinuousAt V t) (hw : ContinuousAt W t) :
    ContinuousAt (fun s => V s ⬝ᵥ W s) t :=
  ((continuous_fst.dotProduct continuous_snd).continuousAt).comp
    (f := fun s => (V s, W s)) (hv.prodMk hw)

private theorem dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}



/-- **Non-negativity of the index form without conjugate points** (point source at `a`):
if the point-source Jacobi tensor (`A(a) = 0`, `A'(a) = I`, zero Wronskian) is invertible on
`(a,b]`, then `I(V) ≥ 0` for every test field with `V(a) = V(b) = 0`. -/
private theorem __p2m_sourceProof_0e9133f36f18ac55 (hSo : IsOpen S) (hSc : IsPreconnected S) (hab : a ≤ b)
    (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVa : V a = 0) (hVb : V b = 0) : 0 ≤ indexForm K V V' a b := by
  rcases eq_or_lt_of_le hab with h | hlt
  · simp [indexForm, h]
  have ha : a ∈ S := hsub ⟨le_rfl, hab⟩
  have hWa : wronskian (A a) (P a) = 0 := by simp [wronskian, hAa]
  have hB : ∀ t ∈ Ioc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) := fun t ht =>
    B_symm (by rw [wronskian_const hSo hSc hA hP hK (hsub (Ioc_subset_Icc_self ht)) ha, hWa])
      (hdet t ht)
  set f := fun t => indexIntegrand (K t) (V t) (V' t)
  have hfc : ContinuousOn f (Icc a b) := fun t ht => by
    have h1 := continuousAt_dot (hV'c t ht) (hV'c t ht)
    have h2 := continuousAt_dot (continuousAt_mulVec (hKc t ht) (hV t ht).continuousAt)
      (hV t ht).continuousAt
    exact (h1.sub h2).continuousWithinAt
  -- lower bound by `φ(t) = ∫_a^t f − ⟨BV,V⟩(t)` for `t ∈ (a,b]`
  have hbound : ∀ t ∈ Ioc a b, (∫ s in a..t, f s) -
      (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t ≤ indexForm K V V' a b := by
    intro t ht
    have hsub' : Icc t b ⊆ S := (Icc_subset_Icc ht.1.le le_rfl).trans hsub
    have hsubI : Icc t b ⊆ Ioc a b := fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
    have hpic := index_eq_picone ht.2 hsub' hA hP
      (fun s hs => hKc s ⟨ht.1.le.trans hs.1, hs.2⟩) (fun s hs => hB s (hsubI hs))
      (fun s hs => hdet s (hsubI hs)) (fun s hs => hV s ⟨ht.1.le.trans hs.1, hs.2⟩)
      (fun s hs => hV'c s ⟨ht.1.le.trans hs.1, hs.2⟩)
    rw [hVb, dotProduct_zero] at hpic
    have hsplit : indexForm K V V' a b = (∫ s in a..t, f s) + indexForm K V V' t b :=
      (integral_add_adjacent_intervals
        ((hfc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1.le)
        ((hfc.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2)).symm
    have hpos : 0 ≤ ∫ s in t..b, (V' s - expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ
        (V' s - expTensor (A s) (P s) *ᵥ V s) :=
      intervalIntegral.integral_nonneg ht.2 fun s _ => dot_self_nonneg _
    linarith
  -- `φ(t) → 0` as `t → a⁺`
  have hF : Tendsto (fun t => ∫ s in a..t, f s) (𝓝[>] a) (𝓝 0) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := f) (by rw [uIcc_of_le hab]; exact hfc.integrableOn_Icc)
    rw [uIcc_of_le hab] at hcont
    have h := (hcont a ⟨le_rfl, hab⟩).tendsto
    rw [intervalIntegral.integral_same] at h
    refine h.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hlt]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hq := tendsto_q_point_source hlt hsub hA hP hAa hPa hdet hV hVa
  have hφ := hF.sub hq
  rw [sub_zero] at hφ
  refine le_of_tendsto hφ ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
  exact hbound t ⟨ht.1, ht.2.le⟩



end PointSource

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_0e9133f36f18ac55) := @SingularityLab.MatrixODE.__p2m_sourceProof_0e9133f36f18ac55
