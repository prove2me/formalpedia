-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.contOn_PiO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:32:05.625982+00:00
-- url     : https://prove2.me/submissions/74ea183d-2b33-4ad2-a294-154e4f9318dd

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Theorems.hex_01.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cont_psiD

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
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (a : Wp) : ContinuousOn (fun p : Mt k r × Mt k r => PiO D p a) (SS D.z) := by
  have h1 : ContinuousOn (fun p : Mt k r × Mt k r => D.π (Matrix.of p.1) a) (SS D.z) := by
    have h0 : ContinuousOn (fun m : Mat k r => D.π m a) (UWset k r D.z) :=
      D.π_cont.clm_apply continuousOn_const
    exact h0.comp continuous_fst.continuousOn fun p hp => hp.1
  have h2 : Continuous fun p : Mt k r × Mt k r => psiD D (Matrix.of p.2) := (cont_psiD D).comp continuous_snd
  exact h2.continuousOn.smul h1
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
