-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_last_eq_courantFischerMinMax_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:55.462937+00:00
-- url     : https://prove2.me/submissions/6b302607-44db-4710-84a9-f0984ea3295d

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_96.hex_b7.Thm_LinearMap_courantFischerMinMax_one
import Theorems.hex_ce.hex_64.Thm_LinearMap_IsSymmetric_eigenvalues_last_eq_iInf_rayleighQuotient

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
theorem _root_.solution {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) = LinearMap.courantFischerMinMax T 1 := by
  calc
    hT.eigenvalues hn (Fin.last n) =
        ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_last_eq_iInf_rayleighQuotient hn
    _ = LinearMap.courantFischerMinMax T 1 := by
      rw [LinearMap.courantFischerMinMax_one]
end LinearMap.IsSymmetric
