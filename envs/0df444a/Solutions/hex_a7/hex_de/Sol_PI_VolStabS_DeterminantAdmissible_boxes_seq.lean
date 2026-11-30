-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.boxes_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:39:20.701327+00:00
-- url     : https://prove2.me/submissions/bd1a665d-1d9e-4b2e-8cb6-b9a5420a3399

import Mathlib
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_91.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmB
import Theorems.hex_18.hex_c0.Thm_PI_VolStabS_DeterminantAdmissible_isOpen_boxS
import Theorems.hex_24.hex_d7.Thm_PI_VolStabS_DeterminantAdmissible_exists_box_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution : ∃ bs : ℕ → Set (ι → Af F), (∀ n, bs n ∈ boxes F ι) ∧ ⋃ n, bs n = univ := by
  have hopen : ∀ s ∈ boxes F ι, IsOpen s := by
    rintro s ⟨D, hD, rfl⟩
    exact isOpen_boxS hD
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable (boxes F ι) hopen
  have hU : ⋃₀ boxes F ι = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨D, hD, hy⟩ := exists_box_mem y
    exact ⟨boxS D, ⟨D, hD, rfl⟩, hy⟩
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sUnion_empty, hU] at hTU
    exact empty_ne_univ hTU
  obtain ⟨bs, rfl⟩ := hTc.exists_eq_range hTne
  refine ⟨bs, fun n => hTS (mem_range_self n), ?_⟩
  rw [← sUnion_range, hTU, hU]
end PI.VolStabS.DeterminantAdmissible
