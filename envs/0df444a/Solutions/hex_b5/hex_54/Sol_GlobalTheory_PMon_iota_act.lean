-- Prove2me | solution 1 for GlobalTheory.PMon.iota_act
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:15:13.956944+00:00
-- url     : https://prove2.me/submissions/55f0cf98-c8fe-4334-928a-c4a8f08c1919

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
theorem solution (g : GQ l) (b : P.R.B) : P.ιB (P.actQ g b) = P.actQdR g (P.ιB b) := by
  have hg : g ∈ GK (botExt l) := by simp [GK, botExt]
  have := (P.PD (botExt l)).ι_comm ⟨g, hg⟩ b
  simp only [P.PD_ι, P.PD_actB, P.PD_actdR] at this
  exact this
