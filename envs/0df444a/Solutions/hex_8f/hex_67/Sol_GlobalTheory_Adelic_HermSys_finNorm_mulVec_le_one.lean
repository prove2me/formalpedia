-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.finNorm_mulVec_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:57:30.22148+00:00
-- url     : https://prove2.me/submissions/c7713a48-a136-47d1-9372-c15e8454e8d3

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_e9.hex_16.Thm_GlobalTheory_Adelic_finSize_nonneg
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_Adelic_pairing_mulVec_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
variable {T}
namespace GlobalTheory.Adelic.HermSys
theorem _root_.solution {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (x : T.PtOver φ) {a : Fin T.n → K}
    (ha : ∀ k, v (a k) ≤ 1) : T.finNorm v x ((T.w.map φ).mulVec a) ≤ 1 :=
  div_le_one_of_le₀ (pairing_mulVec_le T.w φ hv ha _) (finSize_nonneg _ _ _ _)
end GlobalTheory.Adelic.HermSys
