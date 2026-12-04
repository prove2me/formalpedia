-- Prove2me | solution 1 for GlobalTheory.PMon.ev_act
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:15:41.230597+00:00
-- url     : https://prove2.me/submissions/55f03d9f-c087-4d7e-b140-56af7a36f7f5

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
theorem solution (m : ℕ) (g : GQ l) (b : P.R.B) : ev P m (P.actQ g b) = P.actQdR g (ev P m b) := by
  have hg : g ∈ GK (botExt l) := by simp [GK, botExt]
  have hc : ∀ x, P.φB (P.actQ g x) = P.actQ g (P.φB x) := by
    intro x
    have := (P.PD (botExt l)).φ_comm ⟨g, hg⟩ x
    simp only [P.PD_φ, P.PD_actB] at this
    exact this
  have hit : ∀ k x, P.φB^[k] (P.actQ g x) = P.actQ g (P.φB^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc, ih]
  unfold ev
  rw [hit]
  have := (P.PD (botExt l)).ι_comm ⟨g, hg⟩ (P.φB^[m] b)
  simp only [P.PD_ι, P.PD_actB, P.PD_actdR] at this
  exact this
