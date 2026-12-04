-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.path_space_eigen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:06.049922+00:00
-- url     : https://prove2.me/submissions/f35e8ce3-96af-4887-98b3-fc318b29d12a

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_9e.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_eigen_holds
import Theorems.hex_b7.hex_ed.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_shape_holds
import Theorems.hex_36.hex_3b.Thm_Formalism_CohomologicalDescent_Symmetrization_coefficient_operators_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : PathSpaceEigen := by
  intro K P M q _ _ _ _ _ _ EM hEM n lam2 tau a z hz
  obtain ⟨z', hz', he⟩ := hz
  obtain ⟨c, hc1, -, -, -⟩ := coefficient_operators_hold K K (Fin q) P M EM hEM n
  have hle : PathSpace K EM n lam2 tau ≤ LinearMap.ker ((AApoly K EM n).coeff a.val -
      (((shapePoly lam2 tau).coeff a.val : ℤ) : K) • (1 : Module.End K (Tens (Fin q) P M n))) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨κ, ρ, hp, hx⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
      (path_eigen_holds K P M q EM n κ ρ hp.step x hx).2 a.val, (path_shape_holds q n lam2 tau κ ρ hp).1]
  have h1 := hle hz'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h1
  rw [← hc1, ← he, hc1, h1, map_smul]
end Formalism.CohomologicalDescent.BinaryFormsExample
