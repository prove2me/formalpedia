-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_shift_self_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:48.007952+00:00
-- url     : https://prove2.me/submissions/f92cc74a-35ea-4aea-9fda-d02b08a0a271

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_98.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_spec
import Theorems.hex_9a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_d2pi_d2z_eq_d2z

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD.Data
variable {r : ℕ} (X : Data E r)
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)
variable {x τ e}
variable (hx : x ∈ X.dom) (he : hermC τ.1 X.Gm e e = 0) (hq : X.d2q x τ e ≠ 0)
include hx he hq
namespace ReciprocityTheory.ChartRestriction.G.FD.Data
theorem _root_.solution : hermC τ.1 X.Gm (X.d2z x τ e δ) (X.d2z x τ e δ) =
    X.d2q x τ e * δ (X.d2z x τ e δ) := by
  rw [X.unipotent_shift_spec δ hx he hq, X.d2pi_d2z_eq_d2z δ hx he hq]
end ReciprocityTheory.ChartRestriction.G.FD.Data
