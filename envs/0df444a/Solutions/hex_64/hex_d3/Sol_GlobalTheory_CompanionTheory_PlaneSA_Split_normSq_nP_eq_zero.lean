-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Split.normSq_nP_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:50:32.643315+00:00
-- url     : https://prove2.me/submissions/0c963e00-de9f-48e5-81cb-38c441a9701a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
import Theorems.hex_06.hex_42.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_det_toM
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_toM_nP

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
variable {K : Type*} [Field K]
variable {D A C B : K}
namespace GlobalTheory.CompanionTheory.PlaneSA.Split
theorem _root_.solution (hB : B = A ^ 2 - D * C ^ 2) (hD : D ≠ 0) (hB0 : B ≠ 0) (h2 : (2 : K) ≠ 0) :
    (nP D A C B).re ^ 2 - D * (nP D A C B).imI ^ 2 - B * (nP D A C B).imJ ^ 2 +
      D * B * (nP D A C B).imK ^ 2 = 0 := by
  rw [← det_toM hB, toM_nP hB hD hB0 h2, Matrix.det_fin_two_of]
  ring
end GlobalTheory.CompanionTheory.PlaneSA.Split
