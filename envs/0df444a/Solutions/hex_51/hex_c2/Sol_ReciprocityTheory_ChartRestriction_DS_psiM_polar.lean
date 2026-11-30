-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.psiM_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:15:34.65524+00:00
-- url     : https://prove2.me/submissions/0a57e8f4-1957-4a0b-89f8-1b193524d132

import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_ee.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FBridge
import Definitions.hex_e6.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiMExpPmat
import Theorems.hex_69.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_unique
import Theorems.hex_33.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_inP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (μ : Fin n → ℤ) (k : KG ε)
    (z : PCoord ε → ℂ) :
    PsiM T μ (toMK k * NormedSpace.exp (pmat z)) = T.op k * psM T μ (NormedSpace.exp (pmat z)) := by
  have hX := pmat_inP z
  have hex : ∃ (k' : KG ε) (X' : Matrix (Fin n) (Fin n) ℂ), inP ε X' ∧
      toMK k * NormedSpace.exp (pmat z) = toMK k' * NormedSpace.exp X' := ⟨k, pmat z, hX, rfl⟩
  unfold PsiM
  rw [dif_pos hex]
  obtain ⟨hP, hEq⟩ := hex.choose_spec.choose_spec
  obtain ⟨h1, h2⟩ := polar_unique hX hP hEq
  rw [← h2, ← h1]
end ReciprocityTheory.ChartRestriction.DS
