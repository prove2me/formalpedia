-- Prove2me | solution 1 for GlobalTheory.T.anisotropic_quaternion_norm_one_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:32.36546+00:00
-- url     : https://prove2.me/submissions/e5b8717e-5a10-49ea-ba00-1d7e197d4b72

import Mathlib
import Definitions.hex_f7.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompact
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Theorems.hex_0e.hex_c4.Thm_GlobalTheory_CompanionTheory_PlaneSA_isCompact_qn_eq_one_at_place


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
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (s : Pl F), (∀ x : Q d β (Kp s), qn x = 0 → x = 0) → IsCompact {x : Q d β (Kp s) | qn x = 1} := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.isCompact_qn_eq_one_at_place | exact GlobalTheory.CompanionTheory.PlaneSA.isCompact_qn_eq_one_at_place | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.isCompact_qn_eq_one_at_place <;> assumption)
end _root_.GlobalTheory.T
