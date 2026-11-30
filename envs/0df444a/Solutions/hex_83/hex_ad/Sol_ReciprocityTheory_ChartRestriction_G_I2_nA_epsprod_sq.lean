-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.nA_epsprod_sq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:58:20.763366+00:00
-- url     : https://prove2.me/submissions/8701deaf-ead9-4d22-880c-b1efb5ea6f7c

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
import Theorems.hex_24.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_I2_nA_eps_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] (X : PT E)
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {n : ℕ} {γ : Fin n → Vsp X.dim} (hγ : ∀ k, γ k ∈ X.L) :
    (∏ k, (X.eps (γ k) : ℂ)) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => nA_eps_sq X (hγ k)
end ReciprocityTheory.ChartRestriction.G.I2
