-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.NullS.nullStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:17.383588+00:00
-- url     : https://prove2.me/submissions/f4eb91bc-c29a-480e-b769-5055bc15017b

import Definitions.hex_25.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PartialDerivQuadraticPairing
import Definitions.hex_5c.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SumPderivXMem
import Theorems.hex_89.hex_61.Thm_PositivityTheory_Rg_Sw_LC_NullS_mom_mul_dPhi
import Theorems.hex_53.hex_db.Thm_PositivityTheory_Rg_Sw_LC_NullS_fE_mem
import Theorems.hex_5a.hex_5f.Thm_PositivityTheory_Rg_Sw_LC_NullS_fA_mem
import Theorems.hex_cb.hex_52.Thm_PositivityTheory_Rg_Sw_LC_NullS_fL_mem
import Theorems.hex_4a.hex_20.Thm_PositivityTheory_Rg_Sw_LC_NullS_sum_pderiv_X_mem
import Theorems.hex_b0.hex_f2.Thm_PositivityTheory_Rg_Sw_LC_NullS_Qp_mem
import Theorems.hex_77.hex_60.Thm_PositivityTheory_Rg_Sw_LC_NullS_mom_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.NullS
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.NullS
theorem _root_.solution : NullStable := by
  intro m n ε c hc i j P hP
  have hP' : ∀ R ∈ QA ε, mom c (R * P) = 0 := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR
    have e : R * lapS ε c i j P =
        ∑ a, (C (sgn ε a) * R) * dPhi c (a, i, false) (dPhi c (a, j, true) P) := by
      simp only [lapS, dPhi, Finset.mul_sum, Bool.not_false, Bool.not_true]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [e, mom_sum c hc]
    simp only [mom_mul_dPhi c hc, pderiv_C_mul, neg_neg]
    rw [← mom_sum c hc]
    have e3 : (∑ a, C (sgn ε a) * pderiv (a, j, true) (pderiv (a, i, false) R) * P) =
        fL ε i j R * P := by
      simp only [fL, Finset.sum_mul]
    rw [e3]
    exact hP' _ (fL_mem ε i j R hR)
  · intro R hR
    have e : R * eulH c i j P = ∑ a, (R * X (a, j, false)) * dPhi c (a, i, false) P := by
      simp only [eulH, dPhi, Finset.mul_sum, Bool.not_false]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [e, mom_sum c hc]
    simp only [mom_mul_dPhi c hc, Derivation.leibniz, smul_eq_mul]
    rw [Finset.sum_neg_distrib, ← mom_sum c hc]
    have e3 : (∑ a, (R * pderiv (a, i, false) (X (a, j, false)) + X (a, j, false) * pderiv (a, i, false) R) * P) =
        ((∑ a, R * pderiv (a, i, false) (X (a, j, false) : PX m n)) + fE i j R) * P := by
      simp only [fE, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have hS : ((∑ a, R * pderiv (a, i, false) (X (a, j, false) : PX m n)) + fE i j R) ∈ QA ε :=
      add_mem (sum_pderiv_X_mem ε R hR (fun a => (a, i, false)) (fun a => (a, j, false)))
        (fE_mem ε i j R hR)
    rw [e3, hP' _ hS, neg_zero]
  · intro R hR
    have e : R * eulA c i j P = ∑ a, (R * X (a, i, true)) * dPhi c (a, j, true) P := by
      simp only [eulA, dPhi, Finset.mul_sum, Bool.not_true]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [e, mom_sum c hc]
    simp only [mom_mul_dPhi c hc, Derivation.leibniz, smul_eq_mul]
    rw [Finset.sum_neg_distrib, ← mom_sum c hc]
    have e3 : (∑ a, (R * pderiv (a, j, true) (X (a, i, true)) + X (a, i, true) * pderiv (a, j, true) R) * P) =
        ((∑ a, R * pderiv (a, j, true) (X (a, i, true) : PX m n)) + fA i j R) * P := by
      simp only [fA, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have hS : ((∑ a, R * pderiv (a, j, true) (X (a, i, true) : PX m n)) + fA i j R) ∈ QA ε :=
      add_mem (sum_pderiv_X_mem ε R hR (fun a => (a, j, true)) (fun a => (a, i, true)))
        (fA_mem ε i j R hR)
    rw [e3, hP' _ hS, neg_zero]
  · intro R hR
    simp only [mulQ, ← mul_assoc]
    exact hP' _ (mul_mem hR (Qp_mem ε i j))
end PositivityTheory.Rg.Sw.LC.NullS
