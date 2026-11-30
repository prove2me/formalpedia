-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.perp_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:55.240897+00:00
-- url     : https://prove2.me/submissions/61df9f16-02c4-4e99-be69-36afeedbb965

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_2a.hex_ae.Thm_GlobalTheory_RadicalAlg_finrank_perp
import Theorems.hex_9c.hex_d0.Thm_GlobalTheory_RadicalAlg_form_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (U : Submodule ℂ (Fin n → ℂ)) : perp ε (perp ε U) = U := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx y hy
    rw [form_symm, hy x hx, star_zero]
  · have h1 := finrank_perp ε U
    have h2 := finrank_perp ε (perp ε U)
    omega
end GlobalTheory.RadicalAlg
