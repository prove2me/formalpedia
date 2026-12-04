-- Prove2me | solution 1 for GlobalTheory.PMon.fr_q
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:14:53.248419+00:00
-- url     : https://prove2.me/submissions/4094a8d8-f589-4caa-b346-9cc1d311a731

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
theorem solution (m : ℕ) (q : ℚ_[l]) : fr l m (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) q) = algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) q := by
  exact (frobUr l ^ m).commutes q
