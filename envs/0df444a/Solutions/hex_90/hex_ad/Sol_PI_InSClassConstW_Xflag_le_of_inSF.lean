-- Prove2me | solution 1 for PI.InSClassConstW.Xflag_le_of_inSF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:41.836611+00:00
-- url     : https://prove2.me/submissions/945a4e9a-6242-4caf-b562-1977788d0512

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Theorems.hex_aa.hex_61.Thm_PI_InSClassConstW_Xa_mono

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
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.InSClassConstW
theorem _root_.solution {T T' : E} {F : LFlag S r T} {G : LFlag S r T'} (h : InSF F G) (j : ℕ) :
    Xflag G j ≤ Xflag F j := by
  obtain ⟨he, -⟩ := h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  have ha' : a.1 < j := ha
  have h1 : G.fl.e a - F.fl.e a ∈ Xflag F j := Xa_mono F.fl ha'.le (he a)
  have h2 : F.fl.e a ∈ Xflag F j :=
    Submodule.subset_span (s := F.fl.e '' {i : Fin r | i.1 < j}) ⟨a, ha', rfl⟩
  have h3 := add_mem h1 h2
  rw [sub_add_cancel] at h3
  exact h3
end PI.InSClassConstW
