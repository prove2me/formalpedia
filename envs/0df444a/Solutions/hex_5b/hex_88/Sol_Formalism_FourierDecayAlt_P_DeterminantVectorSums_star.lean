-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DeterminantVectorSums.star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:59.304248+00:00
-- url     : https://prove2.me/submissions/229c9ef8-794c-46f2-8c03-42c5dfdc2eb3

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Theorems.hex_b4.hex_3e.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_sumT
import Theorems.hex_2b.hex_b0.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_detVecR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DeterminantVectorSums
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → A)
namespace Formalism.FourierDecayAlt.P.DeterminantVectorSums
theorem _root_.solution (hE : GlRel E) (y : Fin (N + 1) → A) (hy : IsVec E y) (w : ℂ) (j : Fin (N + 1)) :
    ∑ l, Tch E (w - 1) j l * ((w + 1) • y l + ∑ c, E c l * y c) = y j * qdet E w := by
  have h1 : ∀ l, (w + 1) • y l + ∑ c, E c l * y c = y l + ∑ c, Tm E w c l * y c := by
    intro l
    simp only [Tm, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_smul, one_smul, Algebra.smul_def]
    abel
  simp only [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, sumT E hE, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [detVecR E hE y hy]
  abel
end Formalism.FourierDecayAlt.P.DeterminantVectorSums
