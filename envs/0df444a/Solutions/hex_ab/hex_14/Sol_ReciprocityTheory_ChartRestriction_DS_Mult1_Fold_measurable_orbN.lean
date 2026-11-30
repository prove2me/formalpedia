-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.measurable_orbN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:05:31.537875+00:00
-- url     : https://prove2.me/submissions/e0695361-a4dd-45dd-9baf-abd9e9a7dacb

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Theorems.hex_e6.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_bet
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
theorem _root_.solution (D : RealPlaceData k r Wp Wp) : Measurable (orbN D) := by
  haveI : IsFiniteMeasureOnCompacts D.μW := ⟨fun K hK => D.haarW.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts D.μN := ⟨fun K hK => D.haarN.finite_compact K hK⟩
  have hc : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => (Gm q.2 q.1 : Mat k r)) := by
    have h1 : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => (sP q.2 : Mat k r)) :=
      continuous_sP.comp continuous_snd
    have h2 : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => (Matrix.of q.1 : Mat k r)) :=
      continuous_fst
    exact h1.matrix_mul h2
  have hm : Measurable (fun q : Mt k r × (Mt k r × Mt k r) => bet (Gm q.2 q.1)) :=
    measurable_bet.comp (meas_of_cont_lemma_3 (k := k) (r := r) _ hc)
  have hf : StronglyMeasurable
      (Function.uncurry fun (x : Mt k r) (p : Mt k r × Mt k r) => bet (Gm p x)) :=
    hm.stronglyMeasurable
  exact (hf.integral_prod_right (ν := D.μW.prod D.μN)).measurable
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
