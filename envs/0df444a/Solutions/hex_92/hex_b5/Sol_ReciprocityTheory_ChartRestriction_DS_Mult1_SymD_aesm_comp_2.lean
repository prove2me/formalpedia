-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymD.aesm_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:38.086651+00:00
-- url     : https://prove2.me/submissions/8aaa7f89-c4e5-421f-8534-2ce5e2b13f63

import Mathlib
import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Definitions.hex_8a.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PiInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
  ReciprocityTheory.ChartRestriction.DS.Mult1.SymB ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → (Wp →L[ℂ] Wp)}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a => (f a).comp (g a)) μ := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
