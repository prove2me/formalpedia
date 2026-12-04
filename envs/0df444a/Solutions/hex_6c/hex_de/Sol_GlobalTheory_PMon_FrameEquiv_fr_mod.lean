-- Prove2me | solution 1 for GlobalTheory.PMon.FrameEquiv.fr_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:47.432118+00:00
-- url     : https://prove2.me/submissions/4d1531d0-9cfa-489f-8e56-91523c579f07

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusFrameOfPeriodMatrixStatement
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_a2.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamIffFramedGaloisRepresentation
import Theorems.hex_ba.hex_6c.Thm_GlobalTheory_PMon_FrameEquiv_fr_add
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_PMon_FrameEquiv_fr_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameEquiv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PMon.FrameEquiv
theorem _root_.solution {r : ℕ} {c : ↥(MaximalUnramifiedExtension l)} (hc : fr l r c = c) (m : ℕ) : fr l m c = fr l (m % r) c := by
  conv_lhs => rw [← Nat.mod_add_div m r]
  rw [fr_add, fr_mul_self hc]
end GlobalTheory.PMon.FrameEquiv
