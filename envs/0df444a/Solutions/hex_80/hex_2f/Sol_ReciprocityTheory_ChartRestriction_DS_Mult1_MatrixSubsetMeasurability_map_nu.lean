-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.map_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:32:11.042639+00:00
-- url     : https://prove2.me/submissions/db2c46ee-2e3e-46cb-b5e6-44571237ced1

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_me_val
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}
variable {hU : IsClosedSubgroup U}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn U μ) : (nu hU μ).map (fun g : SG hU => g.1) = μ := by
  unfold nu
  rw [(me_val hU).map_comap]
  first | rw [Subtype.range_coe_subtype] | rw [Subtype.range_val_subtype] | skip
  have hae : ∀ᵐ x ∂μ, (Matrix.of x : Mat k r) ∈ U := ae_iff.mpr hμ.conc
  exact Measure.restrict_eq_self_of_ae_mem (hae.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩)
end ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
