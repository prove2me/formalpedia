-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.nuG_openPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:00.41938+00:00
-- url     : https://prove2.me/submissions/5255a3b3-640e-4f60-8296-eb44424dd4e2

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_fd.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_eq_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
section
end
section
variable {k r : ℕ}
end
section
variable {k r : ℕ}
private theorem nuG_isOpenPosMeasure {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) :
    (nuG μ).IsOpenPosMeasure := by
  obtain ⟨c, hc, he⟩ := nuG_eq_smul hμ
  haveI hHaar : (Formalism.REAL.muG (epsG k r)).IsHaarMeasure := by
    first
      | infer_instance
      | (unfold Formalism.REAL.muG; infer_instance)
  constructor
  intro U hU hne
  rw [he, Measure.smul_apply]
  have h0 := hU.measure_ne_zero (Formalism.REAL.muG (epsG k r)) hne
  first
    | exact smul_ne_zero hc h0
    | exact mul_ne_zero (ENNReal.coe_ne_zero.2 hc) h0
end
section
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end
end ReciprocityTheory.ChartRestriction.DS.Mult1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) : (nuG μ).IsOpenPosMeasure := nuG_isOpenPosMeasure hμ
end ReciprocityTheory.ChartRestriction.DS.Mult1
