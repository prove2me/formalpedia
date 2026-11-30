-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.sq_fills_nhds_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:59:41.396937+00:00
-- url     : https://prove2.me/submissions/ca79a5a3-1310-4355-8844-d245ce4b0fb4

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_98.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSquareRootsNearOne
import Theorems.hex_3b.hex_32.Thm_GlobalTheory_CompanionTheory_PlaneSA_map_sq_nhds_one_of_normed
import Theorems.hex_3f.hex_e9.Thm_GlobalTheory_CompanionTheory_PlaneSA_sq_fills_of_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {F : Type} [Field F] [NumberField F] (u : Pl F) :
    ∀ V ∈ 𝓝 (1 : Kp u), ∀ᶠ x in 𝓝 (1 : Kp u), ∃ μ ∈ V, μ ^ 2 = x := by
  intro V hV
  cases u with
  | inl w =>
    have h2 : (2 : w.Completion) ≠ 0 := by
      have : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
      exact two_ne_zero
    have hn : ‖(2 : w.Completion)‖ ≠ 1 := by
      have e : ‖(2 : w.Completion)‖ = ‖InfinitePlace.Completion.extensionEmbedding w 2‖ :=
        ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
          (map_zero _) 2).symm
      rw [e, map_ofNat]
      norm_num
    letI : NontriviallyNormedField w.Completion :=
      NontriviallyNormedField.ofNormNeOne ⟨2, h2, hn⟩
    exact sq_fills_of_map (K := w.Completion) (map_sq_nhds_one_of_normed h2) V hV
  | inr v =>
    letI : NontriviallyNormedField (v.adicCompletion F) := Valued.toNontriviallyNormedField _ _
    have h2 : (2 : v.adicCompletion F) ≠ 0 := by
      have : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
      exact two_ne_zero
    exact sq_fills_of_map (K := v.adicCompletion F) (map_sq_nhds_one_of_normed h2) V hV
end GlobalTheory.CompanionTheory.PlaneSA
