-- Prove2me | solution 1 for GlobalTheory.T.cmFiniteAdele_strong_approx_mod_adelicIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:49:34.946225+00:00
-- url     : https://prove2.me/submissions/3ddc0ed5-981c-422a-b12c-89fc178ca161

import Mathlib
import Definitions.hex_29.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleStrongApproxModAdelicIdeal
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_80.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleStrongApproxModAdelicIdealStatement
import Theorems.hex_e0.hex_d4.Thm_GlobalTheory_AdelicApprox_approx_mod_ideal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)), cc ≠ ⊥ → (∀ (y : AE D) (m : ℕ), 0 < m → ∃ e : D.host.E, ∃ t ∈ IhE D cc, inc D e - y = (m : AE D) * t) ∧ (∀ y : AE D, ∃ n : ℕ, 0 < n ∧ (n : AE D) * y ∈ OhE D) ∧ (∀ s ∈ OhE D, ∀ t ∈ IhE D cc, s * t ∈ IhE D cc) := by
  first | exact @GlobalTheory.AdelicApprox.approx_mod_ideal | exact GlobalTheory.AdelicApprox.approx_mod_ideal | (intros; apply GlobalTheory.AdelicApprox.approx_mod_ideal <;> assumption)
end _root_.GlobalTheory.T
