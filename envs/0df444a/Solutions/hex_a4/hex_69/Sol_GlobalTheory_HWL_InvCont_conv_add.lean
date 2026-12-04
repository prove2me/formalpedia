-- Prove2me | solution 1 for GlobalTheory.HWL.InvCont.conv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:16.260695+00:00
-- url     : https://prove2.me/submissions/7f97c19a-4fb7-45d7-b329-9e07b8ea640f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_ce.hex_02.Thm_GlobalTheory_Cyc_Cont_Bd_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution {a b : PowerSeries ↥LL.1} (ha : Conv a) (hb : Conv b) : Conv (a + b) := fun r h0 h1 => by
  have h := (ha r h0 h1).add (hb r h0 h1)
  rw [add_zero] at h
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  rw [← add_mul, map_add, IntermediateField.coe_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
end GlobalTheory.HWL.InvCont
