-- Prove2me | solution 1 for GlobalTheory.MajHarnack.span_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:04:19.504308+00:00
-- url     : https://prove2.me/submissions/d89fa2b1-2220-4b50-bfa4-b85336694222

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_f9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_posDef
import Theorems.hex_e7.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_quad
import Theorems.hex_af.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_FD_quad_re_nonneg
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.MajHarnack
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (c : Fin X.p0 → ℂ) :
    0 ≤ (hermC τ.1 X.Gm (∑ a, c a • X.colP x τ a) (∑ a, c a • X.colP x τ a)).re := by
  rw [hermC_quad]
  exact quad_re_nonneg (X.gramPos_posDef hx τ).posSemidef c
end GlobalTheory.MajHarnack
