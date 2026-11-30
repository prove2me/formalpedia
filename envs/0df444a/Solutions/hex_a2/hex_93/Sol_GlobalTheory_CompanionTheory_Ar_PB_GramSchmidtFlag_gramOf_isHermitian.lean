-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.gramOf_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:20:53.201202+00:00
-- url     : https://prove2.me/submissions/e7cb8c1c-9231-4278-8622-a4cd92d59985

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (d : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) :
    (gramOf d g).IsHermitian := by
  unfold gramOf
  refine isHermitian_conjTranspose_mul_mul g ?_
  exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
