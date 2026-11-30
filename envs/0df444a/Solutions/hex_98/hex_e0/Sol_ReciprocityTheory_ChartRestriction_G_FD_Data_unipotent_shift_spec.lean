-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_shift_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:04.90521+00:00
-- url     : https://prove2.me/submissions/69c82006-2af1-4bdd-afba-fc3d452b5cdf

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_62.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_FD_rz_spec
import Theorems.hex_52.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_FD_map_det_ne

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
theorem _root_.solution (v : Fin r → ℂ) :
    hermC τ.1 X.Gm v (X.d2z x τ e δ) = X.d2q x τ e * δ (X.d2pi x τ e v) := by
  simp only [d2z]
  rw [rz_spec _ _ (map_det_ne _ _ X.Gm_det)]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
end ReciprocityTheory.ChartRestriction.G.FD.Data
