-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.measurable_Gm_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:22.735054+00:00
-- url     : https://prove2.me/submissions/beb49c81-9150-4ab2-bec0-1e580aba9f31

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
private theorem continuous_sP : Continuous (fun p : Mt k r × Mt k r => (sP p : Mat k r)) := by
  have h2 : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.2 : Mat k r)) := continuous_snd
  have h1 : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r)) := continuous_fst
  exact h2.matrix_mul h1
private theorem meas_of_cont_lemma_3 {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (F : X → Mat k r) (hF : Continuous F) :
    @Measurable X (Mt k r) _ _ (fun x => (F x : Mt k r)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (hF.matrix_elem i j).measurable
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
theorem _root_.solution (x : Mt k r) : Measurable (fun p : Mt k r × Mt k r => Gm p x) := by
  exact meas_of_cont_lemma_3 (k := k) (r := r) (fun p : Mt k r × Mt k r => (Gm p x : Mat k r))
    (continuous_sP.matrix_mul (continuous_const : Continuous fun _ : Mt k r × Mt k r => (Matrix.of x : Mat k r)))
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
