-- Prove2me | solution 1 for GlobalTheory.FlagBundle.QuotDual.restBlock_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:14.423481+00:00
-- url     : https://prove2.me/submissions/07b48dad-00fa-4ed8-8dad-b15eaaceb677

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
import Theorems.hex_2e.hex_db.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_inv_mul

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
namespace GlobalTheory.FlagBundle.QuotDual
theorem _root_.solution {O : Subring K} (τ : ι) {g : Mat m K} (hg : Par k O g) :
    (restBlock k τ g)⁻¹ = restBlock k τ g⁻¹ :=
  Matrix.inv_eq_left_inv (restBlock_inv_mul τ hg)
end GlobalTheory.FlagBundle.QuotDual
