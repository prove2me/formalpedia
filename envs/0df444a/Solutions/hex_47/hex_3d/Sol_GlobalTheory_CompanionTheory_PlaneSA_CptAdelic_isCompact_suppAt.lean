-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.isCompact_suppAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:06.878006+00:00
-- url     : https://prove2.me/submissions/46b3e77b-c77a-450b-a2c6-da6f1fd0cccf

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_f8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupport
import Theorems.hex_5f.hex_c0.Thm_GlobalTheory_CompanionTheory_PlaneSA_CptAdelic_continuous_psi
import Theorems.hex_f8.hex_4e.Thm_GlobalTheory_CompanionTheory_PlaneSA_CptAdelic_suppAt_eq_image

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
theorem _root_.solution {F : Type} [Field F] [NumberField F] (d β : F) (S : Finset (Pl F))
    (h : ∀ s ∈ S, IsCompact {x : Q d β (Kp s) | qn x = 1}) :
    IsCompact (SuppAt d β (S : Set (Pl F))) := by
  rw [suppAt_eq_image]
  exact (isCompact_univ_pi fun s : S => h s.1 s.2).image (continuous_psi d β S)
end GlobalTheory.CompanionTheory.PlaneSA.CptAdelic
