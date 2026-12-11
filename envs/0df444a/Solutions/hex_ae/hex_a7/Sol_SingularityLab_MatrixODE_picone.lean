-- Prove2me | solution 1 for SingularityLab.MatrixODE.picone
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:24:05.511918+00:00
-- url     : https://prove2.me/submissions/e5f0ddc0-eb6b-43de-9d23-1a505af1e1b6

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_cd.hex_e1.Thm_SingularityLab_MatrixODE_HasMDerivAt_inv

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











private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1



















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





















end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}

private theorem HasVDerivAt.dotProduct (hV : HasVDerivAt V V' t) (hW : HasVDerivAt W W' t) :
    HasDerivAt (fun s => V s ⬝ᵥ W s) (V' ⬝ᵥ W t + V t ⬝ᵥ W') t := by
  show HasDerivAt (fun s => ∑ i, V s i * W s i) (∑ i, V' i * W t i + ∑ i, V t i * W' i) t
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => by
    convert (hV i).fun_mul (hW i) using 1

private theorem HasMDerivAt.mulVec {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {A' : Matrix (Fin d) (Fin d) ℝ}
    (hA : HasMDerivAt A A' t) (hV : HasVDerivAt V V' t) :
    HasVDerivAt (fun s => A s *ᵥ V s) (A' *ᵥ V t + A t *ᵥ V') t := fun i => by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => by
    convert (hA i j).fun_mul (hV j) using 1







private theorem symm_dot {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = B) (x y : Fin d → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (B *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, dotProduct_comm]

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

/-- **Picone identity.** -/
private theorem __p2m_sourceProof_49b46d8343fe84b2 {V' : ℝ → Fin d → ℝ} (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) (hV : HasVDerivAt V (V' t) t) :
    HasDerivAt (fun s => (expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ V s)
      (indexIntegrand (K t) (V t) (V' t) -
        (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)) t := by
  have h := ((riccati hA hP hdet).mulVec hV).dotProduct hV
  refine h.congr_deriv ?_
  set B := expTensor (A t) (P t)
  set x := V t
  set y := V' t
  have s1 : (B *ᵥ y) ⬝ᵥ x = (B *ᵥ x) ⬝ᵥ y := by rw [symm_dot hB, dotProduct_comm]
  have s2 : ((B * B) *ᵥ x) ⬝ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, symm_dot hB]
  have s3 : y ⬝ᵥ (B *ᵥ x) = (B *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
  simp only [indexIntegrand, Matrix.sub_mulVec, Matrix.neg_mulVec, add_dotProduct,
    sub_dotProduct, neg_dotProduct, dotProduct_sub]
  linear_combination s1 - s2 - s3











section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}







end PointSource

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_49b46d8343fe84b2) := @SingularityLab.MatrixODE.__p2m_sourceProof_49b46d8343fe84b2
