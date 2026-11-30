-- Prove2me | solution 1 for PI.AmpOrbQuot.ndiag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:55.863215+00:00
-- url     : https://prove2.me/submissions/591c2015-19d4-4e64-8093-4748f3a612eb

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_e3.hex_d1.Thm_PI_AmpOrbQuot_ndiag_term
import Theorems.hex_52.hex_01.Thm_PI_AmpRootCommon_uh_inv_mul
import Theorems.hex_bc.hex_98.Thm_PI_AmpRootCommon_uh_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hU : a ∈ UH (Hpk k r)) (hA : a.BlockTriangular (nβ k r)) (hDa : NDiag a) : NDiag a⁻¹ := by
  have h1 : a * a⁻¹ = 1 := uh_mul_inv hU
  letI : Invertible a := ⟨a⁻¹, uh_inv_mul hU, h1⟩
  have hB : a⁻¹.BlockTriangular (nβ k r) := Matrix.blockTriangular_inv_of_blockTriangular hA
  intro i j hij hjr
  have := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun l _ => ndiag_term hA hB hDa i j l hij hjr),
    ← Matrix.mul_apply, Matrix.one_mul] at this
  exact this
end PI.AmpOrbQuot
