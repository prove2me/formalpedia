-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.adele_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:57:05.188266+00:00
-- url     : https://prove2.me/submissions/a5222270-5def-4a71-ba3d-261229d2dfc8

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {a b : AF F} (h : ∀ u : Pl F, proj u a = proj u b) : a = b := by
  exact Prod.ext (funext fun w => h (Sum.inl w)) (Subtype.ext (funext fun v => h (Sum.inr v)))
end GlobalTheory.CompanionTheory.PlaneSA
