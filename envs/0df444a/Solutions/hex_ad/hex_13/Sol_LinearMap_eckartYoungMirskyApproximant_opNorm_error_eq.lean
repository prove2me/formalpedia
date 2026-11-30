-- Prove2me | solution 1 for LinearMap.eckartYoungMirskyApproximant_opNorm_error_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:22.385666+00:00
-- url     : https://prove2.me/submissions/e3719ee4-841b-44aa-9860-509aba0e6de8

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_d4.hex_d7.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_le
import Theorems.hex_fd.hex_80.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound
import Theorems.hex_a4.hex_24.Thm_LinearMap_eckartYoungMirskyApproximant_opNorm_error_le

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n) :
    ‖(T - T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk)).toContinuousLinearMap‖ =
      T.singularValues k := by
  apply le_antisymm
  · exact eckartYoungMirskyApproximant_opNorm_error_le T hn hk
  · exact eckartYoungMirsky_opNorm_lower_bound T
      (T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk)) hn hk
      (finrank_range_eckartYoungMirskyApproximant_le T hn (Nat.le_of_lt hk))
end LinearMap
