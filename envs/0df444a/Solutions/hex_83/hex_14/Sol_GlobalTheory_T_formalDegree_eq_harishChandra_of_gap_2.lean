-- Prove2me | solution 2 for GlobalTheory.T.formalDegree_eq_harishChandra_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:37.877523+00:00
-- url     : https://prove2.me/submissions/da5dfd28-c967-4abc-97f1-83278335c97f

import Mathlib
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGap
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_1c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGapStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c6.hex_c8.Thm_GlobalTheory_dsig_eq_fdegHC_of_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), Ties D → ∀ (τ : D.what₂.Tau) (h : ℝ), Formalism.QuantumDeterminants.IsHCParam (lamSH D.R (D.hc τ)) → Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ)) h → Formalism.MainNotions.GapDS.thrE (epsSH D.R) + 1 < h → D.dsig τ = Formalism.QuantumDeterminants.fdegHC (lamSH D.R (D.hc τ)) := by
  first | exact @GlobalTheory.dsig_eq_fdegHC_of_gap | exact GlobalTheory.dsig_eq_fdegHC_of_gap | (intros; apply GlobalTheory.dsig_eq_fdegHC_of_gap <;> assumption)
end _root_.GlobalTheory.T
