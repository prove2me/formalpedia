-- Prove2me | solution 1 for PI.VolStabSW.RPA.hasProd_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:19:54.492179+00:00
-- url     : https://prove2.me/submissions/7c01bb0f-3cb5-477e-a93d-d27dcf550ba6

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_c8.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ESSymmApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable (m : ∀ i, Measure (W i)) (L : ∀ i, Set (W i))
variable {m L}
namespace PI.VolStabSW.RPA
theorem _root_.solution (hT : TailH m L) (S : Finset ι) :
    HasProd (fun i : {i // i ∉ S} => am m L i.1) (tl m L S) := by

  obtain ⟨c, hc, h⟩ := hT S
  have h2 : HasProd (fun i : {i // i ∉ S} => am m L i.1) c.toNNReal := by
    have := (ENNReal.tendsto_toNNReal hc).comp h
    unfold HasProd at this ⊢
    convert this using 2 with s
    simp [Function.comp, ENNReal.toNNReal_prod, am]
  unfold tl
  rw [h2.tprod_eq]
  exact h2
end PI.VolStabSW.RPA
