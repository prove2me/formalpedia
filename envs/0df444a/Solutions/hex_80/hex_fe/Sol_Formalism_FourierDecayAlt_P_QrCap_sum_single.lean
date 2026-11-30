-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.sum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:02.050296+00:00
-- url     : https://prove2.me/submissions/6f2a587c-ad71-463e-9210-f4cad2723f5e

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (θ : Fin k → ℝ) :
    ∑ c : Fin k, ((θ c : ℂ) * Complex.I) • Matrix.single (wI k r c.castSucc) (wI k r c.castSucc) (1 : ℂ) =
      Matrix.diagonal (dθ k r θ) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    unfold dθ
    by_cases hin : r ≤ i.val ∧ i.val < r + k
    · rw [dif_pos hin, Finset.sum_eq_single ⟨i.val - r, by omega⟩]
      · rw [if_pos]
        constructor <;> (apply Fin.ext; simp only [wI, Fin.val_castSucc]; omega)
      · intro c _ hc
        rw [if_neg]
        rintro ⟨h1, -⟩
        apply hc
        apply Fin.ext
        have := congrArg Fin.val h1
        simp only [wI, Fin.val_castSucc] at this
        simp only
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hin]
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      rintro ⟨h1, -⟩
      apply hin
      have := congrArg Fin.val h1
      have := c.isLt
      simp only [wI, Fin.val_castSucc] at *
      omega
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hij (h1.symm.trans h2)
end Formalism.FourierDecayAlt.P.QrCap
