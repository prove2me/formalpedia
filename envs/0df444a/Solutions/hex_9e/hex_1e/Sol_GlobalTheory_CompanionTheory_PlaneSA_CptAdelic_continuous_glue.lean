-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.continuous_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:00.382154+00:00
-- url     : https://prove2.me/submissions/cce83d4e-2f42-4179-8367-71f635b23fbb

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_f8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupport
import Theorems.hex_07.hex_77.Thm_GlobalTheory_CompanionTheory_PlaneSA_continuous_inc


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.CptAdelic
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.CptAdelic
theorem _root_.solution {X : Type*} [TopologicalSpace X] (S : Finset (Pl F)) (c : F)
    {f : X → ∀ s : S, Kp s.1} (hf : ∀ s : S, Continuous fun x => f x s) :
    Continuous fun x => glue S c (f x) :=
  continuous_const.add (continuous_finset_sum _ fun s _ =>
    (continuous_inc s.1).comp ((hf s).sub continuous_const))
end GlobalTheory.CompanionTheory.PlaneSA.CptAdelic
