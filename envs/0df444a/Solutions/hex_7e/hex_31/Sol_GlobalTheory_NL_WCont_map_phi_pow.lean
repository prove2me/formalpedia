-- Prove2me | solution 1 for GlobalTheory.NL.WCont.map_phi_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:28:18.804163+00:00
-- url     : https://prove2.me/submissions/d7a9adfd-b133-44a1-95a1-92ea5489156f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Theorems.hex_16.hex_0c.Thm_GlobalTheory_HWL_InvCont_map_act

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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
theorem solution (j : ℕ) (a : (↥(OL LL))⟦X⟧) : PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)
    ((phi l ↥(OL LL) ^ j) a) = (phi l ↥LL.1 ^ j) (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, ← ih]; exact map_act _ _
