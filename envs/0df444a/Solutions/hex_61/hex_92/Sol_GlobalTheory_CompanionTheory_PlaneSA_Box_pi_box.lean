-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Box.pi_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:34.178842+00:00
-- url     : https://prove2.me/submissions/bfe03c52-91a6-4583-8d78-bf2b0f03d16d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Box
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Box
theorem _root_.solution {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i)
    (A : Set (∀ i, X i)) (hA : A ∈ 𝓝 x) :
    ∃ t : ∀ i, Set (X i), (∀ i, t i ∈ 𝓝 (x i)) ∧ ∀ y : ∀ i, X i, (∀ i, y i ∈ t i) → y ∈ A := by
  rw [nhds_pi, Filter.mem_pi] at hA
  obtain ⟨I, -, t, ht, hIt⟩ := hA
  exact ⟨t, ht, fun y hy => hIt fun i _ => hy i⟩
end GlobalTheory.CompanionTheory.PlaneSA.Box
