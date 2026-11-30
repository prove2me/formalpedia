-- Prove2me | solution 1 for LinearMap.IsSymmetric.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:03.035971+00:00
-- url     : https://prove2.me/submissions/b5da67e3-9a12-4bcc-8e4c-895c6c077e11

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_89.hex_ba.Thm_Submodule_exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    (U : Submodule 𝕜 E) (hU : finrank 𝕜 U = n - i.1) :
    ∃ x : E, x ∈ U ∧ x ∈ hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) ∧ x ≠ 0 := by
  refine Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank U
    (hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)) ?_
  rw [hn, hU, hT.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)]
  omega
end LinearMap.IsSymmetric
