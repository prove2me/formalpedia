-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.xa_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:37:11.050102+00:00
-- url     : https://prove2.me/submissions/20ca56d2-13e3-437c-8252-ddcb1897253d

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Theorems.hex_d9.hex_79.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution {T T' : E} {G : FlagG S r T} {G' : FlagG S r T'}
    (h : ∀ a : Fin r, G'.e a - G.e a ∈ G.Xa a.val) (k : ℕ) : G.Xa k ≤ G'.Xa k := by
  induction k with
  | zero =>
    rw [FlagG.Xa, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rw [FlagG.Xa, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j.1 ≤ k := Nat.lt_succ_iff.mp hj
    have h1 : G'.e j ∈ G'.Xa (k + 1) := Submodule.subset_span ⟨j, hj, rfl⟩
    have h2 : G'.e j - G.e j ∈ G'.Xa (k + 1) :=
      xa_mono G' (Nat.le_succ k) (ih (xa_mono G hj' (h j)))
    have h3 := Submodule.sub_mem _ h1 h2
    rw [sub_sub_cancel] at h3
    exact h3
end PI.UnitaryGroupMassFormula.InSRelevantW
