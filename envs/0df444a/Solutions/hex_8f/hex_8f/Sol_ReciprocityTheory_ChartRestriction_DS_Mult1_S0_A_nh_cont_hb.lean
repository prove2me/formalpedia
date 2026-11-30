-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_cont_hb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:12.815682+00:00
-- url     : https://prove2.me/submissions/24e3b000-eb62-44d4-abf9-c2d2e9911f76

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Theorems.hex_22.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_cont_herm_diag
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution : Continuous (fun x : HPar k r' => hb k r' x.1 x.2) := by
  have h := (nh_cont_herm_diag (Hpk k r')).comp (continuous_fst (X := Fin (2 * r' + k + 1) → ℂ) (Y := ℝ))
  unfold hb
  have h2 : Continuous fun x : HPar k r' => (-(herm (Hpk k r') x.1 x.1).re / 2 : ℝ) :=
    ((Complex.continuous_re.comp h).neg).div_const _
  exact (Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
