-- Prove2me | solution 1 for MassDataIdxSteps.imA_g_nonunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:27:51.312243+00:00
-- url     : https://prove2.me/submissions/e8cf7407-5e3f-400c-93b3-d3ceeab62488

import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
import Theorems.hex_07.hex_57.Thm_MassDataIdxSteps_gOf_prime
import Theorems.hex_1d.hex_53.Thm_MassDataIdxSteps_stResZ_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix Pointwise
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) : ¬ IsUnit ((X.B.g : ℕ) : p.1.adicCompletionIntegers X.B.I.F) := by
  intro hu
  obtain ⟨π, -, -⟩ := stResZ_holds X p
  have hd : gOf p ∣ X.B.g := by
    rw [X.g_eq]; unfold gOf; split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hu' : IsUnit ((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu
  have h0 : π ((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have : Fact (gOf p).Prime := ⟨gOf_prime X p⟩
  have h1 := hu'.map π
  rw [h0] at h1
  exact not_isUnit_zero h1
end MassDataIdxSteps
