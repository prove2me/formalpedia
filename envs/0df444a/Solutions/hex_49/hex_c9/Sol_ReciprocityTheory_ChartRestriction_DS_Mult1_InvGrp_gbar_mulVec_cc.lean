-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.gbar_mulVec_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:17:26.315208+00:00
-- url     : https://prove2.me/submissions/a886a2e7-8f67-4f65-96ea-32bc77cf7d93

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_map_conj_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
variable {γ}
variable (hE : IsUnit (embWb k r γ).det)
include hE
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
theorem _root_.solution (g : Mat k r) (v : Fin (2 * r + k + 1) → ℂ) :
    gbar k r γ g *ᵥ cc γ v = cc γ (g *ᵥ v) := by
  have h1 : ∀ w, (embWb k r γ)⁻¹ *ᵥ (embWb k r γ *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec]
  have h2 : ∀ w, embWb k r γ *ᵥ ((embWb k r γ)⁻¹ *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
  unfold gbar cc
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, map_conj_mulVec _ ((embWb k r γ)⁻¹ *ᵥ v),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
