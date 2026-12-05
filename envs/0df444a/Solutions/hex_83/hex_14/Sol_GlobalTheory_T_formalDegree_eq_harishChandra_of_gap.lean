-- Prove2me | solution 1 for GlobalTheory.T.formalDegree_eq_harishChandra_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:56:31.775034+00:00
-- url     : https://prove2.me/submissions/c41d354d-a217-40ee-999d-0d13d8b1b275

import Mathlib
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGap
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_1c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGapStatement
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
theorem solution : ∀ (D : D7), Ties D → ∀ (τ : D.what₂.Tau) (h : ℝ), Formalism.QuantumDeterminants.IsHCParam (lamSH D.R (D.hc τ)) → Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ)) h → Formalism.MainNotions.GapDS.thrE (epsSH D.R) + 1 < h → D.dsig τ = Formalism.QuantumDeterminants.fdegHC (lamSH D.R (D.hc τ)) := by
  first | exact @GlobalTheory.dsig_eq_fdegHC_of_gap | exact GlobalTheory.dsig_eq_fdegHC_of_gap | (intros; apply GlobalTheory.dsig_eq_fdegHC_of_gap <;> assumption)
