-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.gN_le_gbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:45.892255+00:00
-- url     : https://prove2.me/submissions/980bad91-91c0-4a5b-bf0d-1e5a7813007f

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_b6.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixedA
import Theorems.hex_c1.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MixedNormBounds_gN_map_conj
import Theorems.hex_68.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_mul_le
import Theorems.hex_9d.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_nonneg
import Theorems.hex_04.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_gbar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ConjugateNormInequalities
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds
theorem _root_.solution {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det) (y : Mat k r) :
    gN y ≤ (gN (embWb k r γ) * gN (embWb k r γ)⁻¹) ^ 2 * gN (gbar k r γ y) := by
  obtain ⟨y', hy'⟩ : ∃ y', y' = gbar k r γ y := ⟨_, rfl⟩
  have h1 : gN y = gN (gbar k r γ y') := by rw [hy', InvGrp.gbar_gbar hE]
  rw [h1, ← hy']
  unfold gbar
  set E := embWb k r γ
  have hE0 := gN_nonneg E
  have hEi0 := gN_nonneg E⁻¹
  calc gN (E * (E⁻¹ * y' * E).map (starRingEnd ℂ) * E⁻¹)
      ≤ gN E * gN ((E⁻¹ * y' * E).map (starRingEnd ℂ)) * gN E⁻¹ :=
        (gN_mul_le _ _).trans (mul_le_mul_of_nonneg_right (gN_mul_le _ _) hEi0)
    _ = gN E * gN (E⁻¹ * y' * E) * gN E⁻¹ := by rw [gN_map_conj]
    _ ≤ gN E * (gN E⁻¹ * gN y' * gN E) * gN E⁻¹ := by
        gcongr
        exact (gN_mul_le _ _).trans (mul_le_mul_of_nonneg_right (gN_mul_le _ _) hE0)
    _ = (gN E * gN E⁻¹) ^ 2 * gN y' := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds
