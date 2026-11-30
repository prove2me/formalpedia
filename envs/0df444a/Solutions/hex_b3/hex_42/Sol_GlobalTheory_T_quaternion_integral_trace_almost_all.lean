-- Prove2me | solution 1 for GlobalTheory.T.quaternion_integral_trace_almost_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:26:55.67031+00:00
-- url     : https://prove2.me/submissions/588c6b18-6fb9-42d5-9d53-ff963b5b528c

import Mathlib
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAllStatement
import Theorems.hex_fc.hex_53.Thm_GlobalTheory_CompanionTheory_PlaneSA_exists_integral_norm_one_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), d ≠ 0 → β ≠ 0 →
  ∀ᶠ v in Filter.cofinite (α := HeightOneSpectrum (𝓞 F)), ∀ t ∈ Ov v,
    ∃ b : Q d β (Kp (Sum.inr v : Pl F)), qn b = 1 ∧ 2 * b.re = t ∧ IntQ v b := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.exists_integral_norm_one_trace | exact GlobalTheory.CompanionTheory.PlaneSA.exists_integral_norm_one_trace | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.exists_integral_norm_one_trace <;> assumption)
end _root_.GlobalTheory.T
