-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.RegClosure.nhdsNE_neBot_Kp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:45.937511+00:00
-- url     : https://prove2.me/submissions/f864c27a-cc21-4be1-a599-e63e585c6612

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Definitions.hex_d6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegClosure
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.RegClosure
theorem _root_.solution : ∀ u : Pl F, (𝓝[≠] (0 : Kp u)).NeBot
  | .inl w => by
    letI : NontriviallyNormedField w.Completion :=
      { (inferInstance : NormedField w.Completion) with
        non_trivial := ⟨2, by
          have := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero _) 2
          rw [← this, map_ofNat]; norm_num⟩ }
    exact NormedField.nhdsNE_neBot (0 : w.Completion)
  | .inr v => by
    letI := Valued.toNontriviallyNormedField (v.adicCompletion F) (WithZero (Multiplicative ℤ))
    exact NormedField.nhdsNE_neBot (0 : v.adicCompletion F)
end GlobalTheory.CompanionTheory.PlaneSA.RegClosure
