-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.der_hw_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:57:02.799466+00:00
-- url     : https://prove2.me/submissions/9e8f260b-c00a-46b9-acc6-94a9933d14d2

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_a3.hex_aa.Thm_Formalism_CohomologicalDescent_LR_der_diag_iff
import Theorems.hex_0f.hex_37.Thm_Formalism_CohomologicalDescent_LR_hw_rowHom
import Theorems.hex_71.hex_72.Thm_Formalism_CohomologicalDescent_LR_der_hw_raise
import Theorems.hex_06.hex_4c.Thm_Formalism_CohomologicalDescent_LR_der_comm
import Theorems.hex_a3.hex_ab.Thm_Formalism_CohomologicalDescent_LR_fock_der
import Theorems.hex_c8.hex_b4.Thm_Formalism_CohomologicalDescent_LR_fock_smul_right
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r : ℕ} (ν : Fin r → ℕ) (hν : Antitone ν) (a b : Fin r) (hab : a < b) (he : ν a = ν b) :
    der r r b a (hw ℚ le_rfl ν) = 0 := by
  by_contra hne
  have hpos := (fockQPos _ (der r r b a (hw ℚ le_rfl ν)) (der r r b a (hw ℚ le_rfl ν))).2 hne
  have hc := der_comm (n := r) a b b a (hw ℚ le_rfl ν)
  simp only [if_true, der_hw_raise ν a b hab, map_zero, sub_zero] at hc
  have hd := (der_diag_iff _ _).1 (hw_rowHom ν hν)
  rw [fock_der, hc, hd a, hd b, he, sub_self] at hpos
  have h0 : fockQ (hw ℚ le_rfl ν) (0 : MvPolynomial (Fin r × Fin r) ℚ) = 0 := by
    have := fock_smul_right (0 : ℚ) (hw ℚ le_rfl ν) (0 : MvPolynomial (Fin r × Fin r) ℚ)
    simpa using this
  rw [h0] at hpos
  exact lt_irrefl _ hpos
end Formalism.CohomologicalDescent.LR
