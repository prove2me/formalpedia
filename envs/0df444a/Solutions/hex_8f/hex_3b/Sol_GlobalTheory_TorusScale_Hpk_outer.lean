-- Prove2me | solution 1 for GlobalTheory.TorusScale.Hpk_outer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:35:35.466198+00:00
-- url     : https://prove2.me/submissions/710eace7-0318-4660-8fb0-d8d1f511df84

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}
namespace GlobalTheory.TorusScale
theorem _root_.solution (i j p : Fin (2 * r + k + 1)) (hj : j.val < r ∨ r + k < j.val) (hij : i.val + j.val = 2 * r + k) :
    Hpk k r j p = if p = i then 1 else 0 := by
  unfold Hpk
  by_cases e : p = i
  · subst e
    rw [if_pos rfl]
    by_cases h1 : j.val < r
    · rw [if_pos ⟨h1, by omega⟩]
    · rw [if_neg (by omega), if_pos (by omega)]
  · have e' : p.val ≠ i.val := fun x => e (Fin.ext x)
    rw [if_neg e, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end GlobalTheory.TorusScale
