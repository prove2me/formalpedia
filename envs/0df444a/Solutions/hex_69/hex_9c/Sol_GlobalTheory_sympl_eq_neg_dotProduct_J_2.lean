-- Prove2me | solution 2 for GlobalTheory.sympl_eq_neg_dotProduct_J
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:26.420485+00:00
-- url     : https://prove2.me/submissions/64ed933a-5a8d-45c0-b9e1-58608a2ab416

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpace
import Theorems.hex_f9.hex_8f.Thm_GlobalTheory_RealLift_SpLie_sympl_eq_dot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
open GlobalTheory
open Matrix
theorem _root_.solution {l : Type} [Fintype l] [DecidableEq l] (w w' : l ⊕ l → ℝ) :
    GlobalTheory.RealWeil.sympl w w' = -(w ⬝ᵥ (J l ℝ *ᵥ w')) := by
  first
  | exact (GlobalTheory.RealLift.SpLie.sympl_eq_dot w w')
  | (intros; exact (GlobalTheory.RealLift.SpLie.sympl_eq_dot w w'))
  | (apply GlobalTheory.RealLift.SpLie.sympl_eq_dot <;> first | assumption | infer_instance)
