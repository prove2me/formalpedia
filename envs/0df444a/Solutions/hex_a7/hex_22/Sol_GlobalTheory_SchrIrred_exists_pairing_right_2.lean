-- Prove2me | solution 2 for GlobalTheory.SchrIrred.exists_pairing_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:14.314999+00:00
-- url     : https://prove2.me/submissions/46fa71ce-40a5-454e-823c-b59f345eb5c2

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeShiftedCutoffSummable
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulatedSchwartzSeminormPolynomial
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZero
import Theorems.hex_4c.hex_b5.Thm_GlobalTheory_ArchUniqStd_exists_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SchrIrred
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem _root_.solution [FiniteDimensional ℝ V] {P : V → V → ℝ} (h : GlobalTheory.ArchUniq.IsPairing P) (L : V →L[ℝ] ℝ) :
    ∃ b, ∀ y, P y b = L y := by
  first
  | exact (GlobalTheory.ArchUniqStd.exists_right h L)
  | (intros; exact (GlobalTheory.ArchUniqStd.exists_right h L))
  | (apply GlobalTheory.ArchUniqStd.exists_right <;> first | assumption | infer_instance)
