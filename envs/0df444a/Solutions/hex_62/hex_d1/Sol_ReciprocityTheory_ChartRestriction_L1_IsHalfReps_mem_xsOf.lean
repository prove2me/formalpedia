-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.IsHalfReps.mem_xsOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T13:33:18.781566+00:00
-- url     : https://prove2.me/submissions/1bd8a0f9-bcd6-4a78-9f69-d22462cc8beb

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_d5.hex_93.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedHalf
import Theorems.hex_49.hex_f5.Thm_Formalism_L2_Th1_F_pInjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable {L : PeriodPair} {α : ℂ} {T : Finset ℂ}
namespace ReciprocityTheory.ChartRestriction.L1
namespace IsHalfReps
theorem _root_.solution (h : IsHalfReps L α T) (hs : MulStable L α) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassP z ∈ xsOf L T ↔ α * z ∈ L.lattice := by
  constructor
  · intro hx
    obtain ⟨P, hP, hPz⟩ := Finset.mem_image.mp hx
    rcases (pInjective L z P hz (h.notMem hP)).mp hPz.symm with h1 | h1
    · have e : α * z = α * (z - P) + α * P := by ring
      rw [e]; exact add_mem (hs _ h1) (h.1 P hP).1
    · have e : α * z = α * (z + P) - α * P := by ring
      rw [e]; exact sub_mem (hs _ h1) (h.1 P hP).1
  · intro hk
    obtain ⟨P, hP, h1⟩ := h.2.2 z hk hz
    exact Finset.mem_image.mpr ⟨P, hP, ((pInjective L z P hz (h.notMem hP)).mpr h1).symm⟩
end IsHalfReps
end ReciprocityTheory.ChartRestriction.L1
