-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.sP_Iv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:08:22.561058+00:00
-- url     : https://prove2.me/submissions/bf55c84e-de31-4bf8-8bf7-c521e5cf9b79

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Theorems.hex_0f.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_det_unit_G
import Theorems.hex_b4.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mul_inv_G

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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {p : Mt k r × Mt k r} (hp : p ∈ SS z) : sP (Iv p) = (sP p)⁻¹ := by
  have hu := det_unit_G hp.1.1
  have h1 := mul_inv_G hp.1.1
  show (Matrix.of p.1 : Mat k r)⁻¹ * (Matrix.of p.2 : Mat k r)⁻¹ * ((Matrix.of p.1 : Mat k r)⁻¹)⁻¹ *
      (Matrix.of p.1 : Mat k r)⁻¹ = ((Matrix.of p.2 : Mat k r) * Matrix.of p.1)⁻¹
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, mul_assoc, h1, mul_one]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
