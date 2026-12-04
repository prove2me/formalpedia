-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalKindPf.cramer_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:54:48.853727+00:00
-- url     : https://prove2.me/submissions/01e2a487-902d-4d95-b5cc-a6d4d9634950

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Theorems.hex_66.hex_05.Thm_Formalism_L2_SG_Pf_ScalKindPf_det_updateCol_last_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalKindPf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI.ScalarPairDr.W
open scoped Matrix
variable {K : Type} [Field K] {r : ℕ}
namespace Formalism.L2.SG.Pf.ScalKindPf
theorem _root_.solution (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (v : Fin (r + 1) → K) (c : K)
    (h : A *ᵥ v = Pi.single (Fin.last r) c) :
    A.det * v (Fin.last r) = c * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have h1 : Matrix.cramer A (A *ᵥ v) = A.det • v := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h2 := congrFun h1 (Fin.last r)
  rw [h, Matrix.cramer_apply, det_updateCol_last_single, Pi.smul_apply, smul_eq_mul] at h2
  exact h2.symm
end Formalism.L2.SG.Pf.ScalKindPf
