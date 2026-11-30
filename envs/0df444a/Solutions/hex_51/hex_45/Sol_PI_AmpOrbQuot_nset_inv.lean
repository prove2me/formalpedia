-- Prove2me | solution 1 for PI.AmpOrbQuot.nset_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:13.62316+00:00
-- url     : https://prove2.me/submissions/ae541447-efa1-4bca-b5b9-f2bce0d52d42

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_b8.hex_a7.Thm_PI_AmpOrbQuot_nset_iff
import Theorems.hex_23.hex_ad.Thm_PI_AmpOrbQuot_uh_inv
import Theorems.hex_88.hex_48.Thm_PI_AmpOrbQuot_ndiag_inv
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
theorem _root_.solution {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ Nset k r) :
    a⁻¹ ∈ Nset k r := by
  rw [nset_iff] at ha ⊢
  obtain ⟨h1, h2, h3⟩ := ha
  have hh : a * a⁻¹ = 1 := uh_mul_inv h1
  letI : Invertible a := ⟨a⁻¹, uh_inv_mul h1, hh⟩
  exact ⟨uh_inv h1, Matrix.blockTriangular_inv_of_blockTriangular h2, ndiag_inv h1 h2 h3⟩
end PI.AmpOrbQuot
