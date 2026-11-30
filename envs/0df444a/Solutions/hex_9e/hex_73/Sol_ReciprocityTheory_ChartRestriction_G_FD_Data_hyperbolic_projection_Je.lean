-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.hyperbolic_projection_Je
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:46.424496+00:00
-- url     : https://prove2.me/submissions/69b7affb-8d81-44a2-995a-9ab507daa778

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_25.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_coeff_b_apply
import Theorems.hex_a0.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_coeff_a_apply
import Theorems.hex_0f.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_projection_apply
import Theorems.hex_fd.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermitian_pairing_Je_e
import Theorems.hex_1e.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermitian_pairing_Je_Je_zero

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
theorem _root_.solution : X.d2pi x τ e (X.Jp x τ e) = 0 := by
  rw [hyperbolic_projection_apply, hyperbolic_coeff_a_apply, hyperbolic_coeff_b_apply, X.hermitian_pairing_Je_Je_zero hx he, X.hermitian_pairing_Je_e, inv_mul_cancel₀ hq]
  simp
end ReciprocityTheory.ChartRestriction.G.FD.Data
