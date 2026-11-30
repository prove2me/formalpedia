-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.uqU_mem_Kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:53:47.793249+00:00
-- url     : https://prove2.me/submissions/2ff1bf4c-9118-4330-bf12-b8d0cf27132e

import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Theorems.hex_14.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uqU_Jm_allTrue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {k : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) :
    g ∈ Kset (fun _ : Fin k => true) := by
  have h : gᴴ * Jm (fun _ : Fin k => true) * g = Jm (fun _ : Fin k => true) := hg
  rw [uqU_Jm_allTrue, Matrix.mul_one] at h
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose]
    exact h
  · rw [uqU_Jm_allTrue, Matrix.mul_one, Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.DS.HW
