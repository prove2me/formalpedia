-- Prove2me | solution 1 for GlobalTheory.SgInf.list_sum_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:03.180025+00:00
-- url     : https://prove2.me/submissions/bdde2db2-e12f-4579-b224-e9d881df0b9f

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGroStatement
import Definitions.hex_ee.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoAverageL2CompactStatement
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BallMeanContinuousLinearFunctionalStatement
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothFunctionalOrbitSmoothVectorStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompactStatement
import Definitions.hex_ff.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousLimitUniformCauchyStatement
import Definitions.hex_28.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BoundedEquivariantMapSmoothContinuousSeminormBou

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
theorem solution {ι : Type} (l : List ι) (A a b : ι → ENNReal)
    (h : ∀ i ∈ l, A i ≤ 2 * a i + 2 * b i) :
    (l.map A).sum ≤ 2 * (l.map a).sum + 2 * (l.map b).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have h1 := h w List.mem_cons_self
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    calc A w + (l.map A).sum ≤ (2 * a w + 2 * b w) + (2 * (l.map a).sum + 2 * (l.map b).sum) :=
          add_le_add h1 h2
      _ = 2 * a w + 2 * (l.map a).sum + (2 * b w + 2 * (l.map b).sum) := by
          rw [add_add_add_comm]
