-- Prove2me | solution 1 for GlobalTheory.PMon.q_mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:15:20.203893+00:00
-- url     : https://prove2.me/submissions/bc73e835-33f6-46bb-869f-d1a0d9996859

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
theorem solution (q : ℚ_[l]) : algebraMap ℚ_[l] P.R.BdR q ∈ Fil P 0 := by
  show _ ∈ ((P.PD (botExt l)).Fil 0 : Set P.R.BdR)
  rw [IsScalarTower.algebraMap_apply ℚ_[l] ↥(botExt l).1 P.R.BdR q, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (P.PD (botExt l)).one_mem
