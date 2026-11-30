-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.qmap_psi_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:00:47.391509+00:00
-- url     : https://prove2.me/submissions/fd57d9b4-acb5-4de3-b2af-4cbc72967b78

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_f8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupport
import Theorems.hex_7e.hex_fa.Thm_GlobalTheory_CompanionTheory_PlaneSA_CptAdelic_proj_glue_notMem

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
theorem _root_.solution (d β : F) (S : Finset (Pl F)) (x : ∀ s : S, Q d β (Kp s.1)) {u : Pl F}
    (hu : u ∉ S) : qmap (proj u) (psi d β S x) = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · exact (proj_glue_notMem S 1 _ hu).trans (map_one _)
  · exact (proj_glue_notMem S 0 _ hu).trans (map_zero _)
  · exact (proj_glue_notMem S 0 _ hu).trans (map_zero _)
  · exact (proj_glue_notMem S 0 _ hu).trans (map_zero _)
end GlobalTheory.CompanionTheory.PlaneSA.CptAdelic
