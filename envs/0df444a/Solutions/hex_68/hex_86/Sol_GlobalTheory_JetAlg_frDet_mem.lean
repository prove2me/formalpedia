-- Prove2me | solution 1 for GlobalTheory.JetAlg.frDet_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:20.600555+00:00
-- url     : https://prove2.me/submissions/8a2ab409-24ab-4535-a637-c52576e7ec55

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
import Theorems.hex_23.hex_15.Thm_GlobalTheory_JetAlg_X_mem
import Theorems.hex_46.hex_06.Thm_GlobalTheory_JetAlg_det_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem solution (τ : ι) : frDet ℂ a τ ∈ algPol (ι × Fin a × Fin a) := by
  exact det_mem _ fun _ _ => X_mem _
