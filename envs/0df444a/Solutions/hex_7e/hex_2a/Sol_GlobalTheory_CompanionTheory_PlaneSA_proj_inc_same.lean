-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.proj_inc_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:11:56.393094+00:00
-- url     : https://prove2.me/submissions/52a0d3ac-5b89-4d0b-9351-2b15bb61b2bf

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
theorem _root_.solution (u : Pl F) (y : Kp u) : proj u (inc u y) = y := by
  classical
  cases u with
  | inl w => exact Pi.single_eq_same w y
  | inr v => exact Pi.single_eq_same v y
end GlobalTheory.CompanionTheory.PlaneSA
