-- Prove2me | solution 1 for GlobalTheory.FlagBundle.QuotDual.span_dualBlock_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:21.33768+00:00
-- url     : https://prove2.me/submissions/9b82104a-e0e9-4b6a-bac1-1ffc54f72ccd

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
import Theorems.hex_07.hex_9a.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_mul
import Theorems.hex_5c.hex_57.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_inv
import Theorems.hex_cf.hex_ad.Thm_GlobalTheory_FlagBundle_QuotDual_span_mul_le
import Theorems.hex_35.hex_df.Thm_GlobalTheory_FlagBundle_QuotDual_par_generic
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_90.hex_48.Thm_GlobalTheory_FlagBundle_Fr_mem_iff
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_FlagBundle_Mat_mul_inv_rev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
variable {M : RatModel F Ω} {S : Fr M m k} {A₀ : Mat m Ω}
namespace GlobalTheory.FlagBundle.QuotDual
theorem _root_.solution (τ : ι) (h₀ : A₀ ∈ S.S (genericPoint M.Z)) {z : M.Z} {A A' : Mat m Ω} (hA : A ∈ S.S z)
    (hA' : A' ∈ S.S z) : Submodule.span (M.O z) (Set.range (dualBlock k τ A₀ A')) ≤
      Submodule.span (M.O z) (Set.range (dualBlock k τ A₀ A)) := by
  have hg := (Fr.mem_iff hA).1 hA'
  have e : A' * A₀⁻¹ = (A' * A⁻¹) * (A * A₀⁻¹) := by
    rw [← mul_assoc, mul_assoc A', Mat.inv_mul (Fr.det_ne hA), mul_one]
  have e2 : dualBlock k τ A₀ A' = (restBlock k τ (A' * A⁻¹)⁻¹).transpose * dualBlock k τ A₀ A := by
    show ((restBlock k τ (A' * A₀⁻¹))⁻¹).transpose = _ * ((restBlock k τ (A * A₀⁻¹))⁻¹).transpose
    rw [e, restBlock_mul τ _ (par_generic h₀ hA), Matrix.mul_inv_rev, Matrix.transpose_mul, restBlock_inv τ hg]
  rw [e2]
  exact span_mul_le _ _ _ fun i j => (hg.inv τ).1 _ _
end GlobalTheory.FlagBundle.QuotDual
