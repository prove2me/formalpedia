-- Prove2me | solution 1 for PI.VolStabS.RPA.tl_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:06:21.399862+00:00
-- url     : https://prove2.me/submissions/d9ced873-e982-4e0b-b6b3-b14fa18d2b2c

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_08.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ESSymmApply
import Theorems.hex_c7.hex_e3.Thm_PI_VolStabS_RPA_tl_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable (m : ∀ i, Measure (W i)) (L : ∀ i, Set (W i))
variable {m L}
namespace PI.VolStabS.RPA
theorem _root_.solution [DecidableEq ι] (hT : TailH m L) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (h0 : am m L i = 0) : tl m L S = 0 := by
  have h := tl_split hT (Finset.subset_insert i S)
  rw [Finset.insert_sdiff_of_notMem _ hi, Finset.sdiff_self, insert_empty_eq, Finset.prod_singleton, h0,
    zero_mul] at h
  exact h
end PI.VolStabS.RPA
