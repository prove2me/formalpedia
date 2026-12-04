-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Transfer.inv_mul_cancel_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:57.818831+00:00
-- url     : https://prove2.me/submissions/259dc904-6330-456e-af5e-b02d0b83cb54

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
namespace GlobalTheory.FlagBundle.Transfer
theorem _root_.solution {K : Type} [Field K] {g : Mat m K} (hg : ∀ τ, (g τ).det ≠ 0) (X : Mat m K) :
    g⁻¹ * (g * X) = X := by
  rw [← mul_assoc, Mat.inv_mul hg, one_mul]
end GlobalTheory.FlagBundle.Transfer
