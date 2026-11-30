-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.xiV_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:27:28.020674+00:00
-- url     : https://prove2.me/submissions/298c3116-f224-431e-a50e-6c0233878d90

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
theorem _root_.solution (ξ : Fin r → ℂ) : C2.xiV k r ξ = ∑ a : Fin r, ξ a • ee k r a  := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Formalism.FourierDecayAlt.P.Dx2.DF.ee, bvec, Pi.single_apply, mul_ite, mul_one, mul_zero]
  unfold Formalism.FourierDecayAlt.C2.xiV
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val, h⟩]
    · rw [if_pos]
      exact Fin.ext rfl
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext (by have := congrArg Fin.val e; simpa [eI] using this.symm))
    · exact fun hh => absurd (Finset.mem_univ _) hh
  · refine (Finset.sum_eq_zero (fun b _ => ?_)).symm
    rw [if_neg]
    intro e
    have := congrArg Fin.val e
    simp [eI] at this
    exact h (this ▸ b.isLt)

