-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Split.lift_un
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:52.757978+00:00
-- url     : https://prove2.me/submissions/abf1a0a0-f38f-4abc-9c9a-bb62663bea69

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
import Theorems.hex_e2.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_qmap_un
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_un_zero
import Theorems.hex_4e.hex_cf.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_q_ext
import Theorems.hex_cb.hex_b8.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_qmap_lift_same
import Theorems.hex_c2.hex_1a.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_qmap_lift_ne
import Theorems.hex_cf.hex_69.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_ne
import Theorems.hex_7e.hex_2a.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_same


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Split
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.Split
theorem _root_.solution (u : Pl F) (n : Q d β F) (c : Kp u) : lift u (un n c) = un n (inc u c) := by
  refine q_ext fun u' => ?_
  rw [qmap_un]
  by_cases h : u' = u
  · subst h
    rw [qmap_lift_same, proj_inc_same]
  · rw [qmap_lift_ne h, proj_inc_ne h, un_zero]
end GlobalTheory.CompanionTheory.PlaneSA.Split
