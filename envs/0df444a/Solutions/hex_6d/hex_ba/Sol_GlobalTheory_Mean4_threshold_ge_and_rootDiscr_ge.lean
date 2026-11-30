-- Prove2me | solution 1 for GlobalTheory.Mean4.threshold_ge_and_rootDiscr_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:22.952959+00:00
-- url     : https://prove2.me/submissions/c5d86d81-f179-46c8-a5f0-624a7e97eaac

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThresholdAndLogComparison
import Theorems.hex_4e.hex_1b.Thm_GlobalTheory_Mean4_twelve_le_mul_sq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), 2 < D.R.f * (Y.N - 1) → (∀ u g, WeightHyp Y u g → 48 ≤ bigB0 Y u g) ∧ 1 ≤ D.host.rdE ∧ ∀ B : ℝ, 1 ≤ B → Real.log B ≤ lg D B := by
  intro D Y h
  have hrd : 1 ≤ D.host.rdE := by
    unfold Formalism.BasicNotions.Host.rdE
    apply Real.one_le_rpow
    · have h0 := NumberField.discr_ne_zero D.host.E
      have h1 : (1 : ℤ) ≤ |NumberField.discr D.host.E| := Int.one_le_abs h0
      exact_mod_cast h1
    · positivity
  refine ⟨fun u g hw => ?_, hrd, fun B hB => ?_⟩
  · have h12 : (12 : ℝ) ≤ (D.R.f : ℝ) * (Y.N : ℝ) ^ 2 := by exact_mod_cast twelve_le_mul_sq _ _ h
    have hs : 0 ≤ supAbs Y u := Real.iSup_nonneg fun _ => abs_nonneg _
    have hq : 0 ≤ supAbs Y u / g := div_nonneg hs hw.1.le
    unfold bigB0
    nlinarith
  · unfold lg
    have h1 : Real.log B ≤ Real.log (B * D.host.rdE) :=
      Real.log_le_log (by linarith) (by nlinarith)
    linarith [abs_nonneg (dlogL D 1)]
end GlobalTheory.Mean4
