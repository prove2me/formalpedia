-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.fix_X
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:27:19.556068+00:00
-- url     : https://prove2.me/submissions/67428957-f896-4976-b045-61d1eab369b5

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution {h : B.Mat k r} (hme : ∀ a : Fin r, h *ᵥ ee k r a = ee k r a) (ξ : Fin r → ℂ) :
    h *ᵥ C2.xiV k r ξ = C2.xiV k r ξ  := by
  have hx : C2.xiV k r ξ = ∑ a, ξ a • ee k r a := by
    funext i
    simp only [C2.xiV, Finset.sum_apply, Pi.smul_apply, ee, bvec, eI, smul_eq_mul]
    by_cases hi : (i : ℕ) < r
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp [Pi.single_apply]
      · intro a _ ha
        rw [Pi.single_apply, if_neg]
        · simp
        · intro h; apply ha; apply Fin.ext; have := congrArg Fin.val h; simpa using this.symm
      · simp
    · rw [dif_neg hi]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [Pi.single_apply, if_neg]
      · simp
      · intro h; apply hi; have := congrArg Fin.val h; simp at this; omega
  rw [hx, Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul, hme]

