-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.representation_continuousOn_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:02.902579+00:00
-- url     : https://prove2.me/submissions/18769e57-901a-4c79-bf92-e7461014eb37

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (X : SigData k r) (z : Fin (2 * r + k + 1) → ℂ) (hCG : IsClosedSubgroup (GV k r)) (x : X.Hs) :
    ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) => X.σ (Matrix.of q.2.2 * Matrix.of q.2.1) x) (EE k r z) := by
  have hm : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => (Matrix.of q.2.2 * Matrix.of q.2.1 : Mat k r)) :=
    (continuous_snd.comp continuous_snd).matrix_mul (continuous_fst.comp continuous_snd)
  exact (X.rep.2.2 x).comp hm.continuousOn fun _ hq => hCG.mul_mem _ hq.2.2.1 _ hq.2.1.1
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
