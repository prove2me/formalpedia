-- Prove2me | solution 2 for GlobalTheory.T.integralModel_value_prod_zpow_localUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:15:01.852486+00:00
-- url     : https://prove2.me/submissions/d28d1b2c-5aac-4cd4-b3ac-b11682be8ca9

import Mathlib
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnits
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnitsStatement
import Theorems.hex_55.hex_f8.Thm_GlobalTheory_Poinc_RatModel_val_prod_zpow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] (M : RatModel o' Ω) {K : Type} [Field K] (y : Sp K ⟶ M.Z) (z : M.Z), (∀ w, y w ⤳ z) → ∀ {ι : Type} (s : Finset ι) (f : ι → Ω) (m : ι → ℤ), (∀ i, f i ≠ 0 ∧ f i ∈ M.O z ∧ (f i)⁻¹ ∈ M.O z) → M.val y (∏ i ∈ s, f i ^ m i) = ∏ i ∈ s, M.val y (f i) ^ m i := by
  first | exact @GlobalTheory.Poinc.RatModel.val_prod_zpow | exact GlobalTheory.Poinc.RatModel.val_prod_zpow | (intros; apply GlobalTheory.Poinc.RatModel.val_prod_zpow <;> assumption)
end _root_.GlobalTheory.T
