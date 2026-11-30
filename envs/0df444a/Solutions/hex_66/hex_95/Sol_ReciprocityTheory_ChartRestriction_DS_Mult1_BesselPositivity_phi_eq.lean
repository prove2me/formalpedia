-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:24.707574+00:00
-- url     : https://prove2.me/submissions/48df66dd-2606-444b-8444-62f36aaaf424

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ec.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_fold_sq
import Theorems.hex_ff.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_fold
import Theorems.hex_9e.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intPhi
import Theorems.hex_02.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_ae_mem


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
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) :
    ∫ g, phi D c ξ (Matrix.of g) ∂D.μG =
      ((∫ g, bet D (Matrix.of g) * ‖Bv D c ξ (Matrix.of g)‖ ^ 2 ∂D.μG : ℝ) : ℂ) := by
  rw [fold D H (intPhi D H hc ξ), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [bp_ae_mem D.haarG] with g hg
  rw [fold_sq D H hc ξ hg, Complex.ofReal_mul]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
