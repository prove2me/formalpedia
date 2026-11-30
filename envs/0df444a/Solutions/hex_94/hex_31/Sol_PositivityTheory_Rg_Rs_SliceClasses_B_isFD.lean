-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.B_isFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:58:07.143596+00:00
-- url     : https://prove2.me/submissions/a393f014-6971-4454-82bd-51c847c2d14c

import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
import Theorems.hex_c6.hex_cb.Thm_GroundTheory_Global_existsUnique_sub_mem_fundamentalSet
import Theorems.hex_ac.hex_07.Thm_GroundTheory_Global_measurableSet_fundamentalSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {ι : Type} [Fintype ι]
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution : IsAddFundamentalDomain (B_lat K ι) (Set.univ.pi fun _ : ι => GroundTheory.Global.fundamentalSet K)
    (Measure.pi fun _ : ι => GroundTheory.Global.adeleMeasure K) := by
  classical
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ => GroundTheory.Global.measurableSet_fundamentalSet K).nullMeasurableSet fun X => ?_
  choose k hk huniq using fun p => GroundTheory.Global.existsUnique_sub_mem_fundamentalSet K (X p)
  refine ⟨⟨fun p => algebraMap K 𝔸[K] (-k p), fun p => -k p, rfl⟩, ?_, ?_⟩
  · intro p _
    change algebraMap K 𝔸[K] (-k p) + X p ∈ GroundTheory.Global.fundamentalSet K
    rw [map_neg, neg_add_eq_sub]
    exact hk p
  · rintro ⟨_, ξ, rfl⟩ h
    refine Subtype.ext (funext fun p => ?_)
    have : -ξ p = k p := huniq p (-ξ p) (by
      show X p - algebraMap K 𝔸[K] (-ξ p) ∈ GroundTheory.Global.fundamentalSet K
      have hp : algebraMap K 𝔸[K] (ξ p) + X p ∈ GroundTheory.Global.fundamentalSet K := h p (mem_univ p)
      rwa [map_neg, sub_neg_eq_add, add_comm])
    change algebraMap K 𝔸[K] (ξ p) = algebraMap K 𝔸[K] (-k p)
    rw [← this, neg_neg]
end PositivityTheory.Rg.Rs.SliceClasses
