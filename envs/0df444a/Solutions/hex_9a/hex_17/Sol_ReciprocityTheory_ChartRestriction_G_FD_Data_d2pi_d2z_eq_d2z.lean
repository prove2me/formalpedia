-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.d2pi_d2z_eq_d2z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:38:06.26905+00:00
-- url     : https://prove2.me/submissions/4dee256b-5cbf-49c0-836a-ba39a90e6d98

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_f1.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_projection_of_perp
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_orthogonal_e
import Theorems.hex_0a.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_orthogonal_Je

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
theorem _root_.solution : X.d2pi x τ e (X.d2z x τ e δ) = X.d2z x τ e δ := X.hyperbolic_projection_of_perp hx he hq (X.unipotent_shift_orthogonal_e δ hx he hq) (X.unipotent_shift_orthogonal_Je δ hx he hq)
end ReciprocityTheory.ChartRestriction.G.FD.Data
