-- Prove2me | solution 1 for GlobalTheory.MajHarnack.ppos_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:03:50.178603+00:00
-- url     : https://prove2.me/submissions/9d703cbc-29eb-4e9d-950e-0992e03c8874

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_ed.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_det_ne
import Theorems.hex_d4.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_ppos_eq_of
import Theorems.hex_2e.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_zero_left
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
    X.ppos x τ (∑ a, c a • X.colP x τ a) = ∑ a, c a • X.colP x τ a := by
  apply X.ppos_eq_of x τ (X.gramPos_det_ne hx τ)
  intro b
  show hermC τ.1 X.Gm (∑ a, c a • X.colP x τ a - ∑ a, c a • X.colP x τ a) (X.colP x τ b) = 0
  rw [sub_self, hermC_zero_left]
end GlobalTheory.MajHarnack
