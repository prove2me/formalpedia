-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:33:01.34743+00:00
-- url     : https://prove2.me/submissions/a837e0b2-1eb4-4d2c-a5d3-19ea05d9b497

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution (N : NumDatum) (l : ℕ) (Z : Finset (RPl N.R)) (hZ : IsReps N l Z)
    (f : RPl N.R → ℝ) :
    ∑ z, f z = ∑ z ∈ Z, ∑ s : ZMod (N.ordP l), f (N.pos l z s.val) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => N.pos l p.1 p.2.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro p hp q hq h
    exact (hZ _).unique ⟨(Finset.mem_product.1 hp).1, h⟩ ⟨(Finset.mem_product.1 hq).1, rfl⟩
  · intro z _
    obtain ⟨p, hp, -⟩ := hZ z
    exact ⟨p, Finset.mem_product.2 ⟨hp.1, Finset.mem_univ _⟩, hp.2⟩
end GlobalTheory.LevelsOrbits
