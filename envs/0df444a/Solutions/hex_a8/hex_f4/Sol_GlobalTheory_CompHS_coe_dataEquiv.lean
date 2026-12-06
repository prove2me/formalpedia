-- Prove2me | solution 1 for GlobalTheory.CompHS.coe_dataEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:12.237061+00:00
-- url     : https://prove2.me/submissions/430e17ab-8af3-41b0-b9a9-b8f357ec1cd7

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
variable (G : Geo F) (T : ℕ) (hT : G.D + 1 ≤ T) {S : ℕ → Type} [∀ j, AddCommGroup (S j)] [∀ j, Module F (S j)]
  [∀ j, Module (𝓞 F) (S j)] [∀ j, IsScalarTower (𝓞 F) F (S j)] (ψ : ∀ j, S j →ₗ[F] G.Sec j)
  (hψ : ∀ j, Function.Injective (ψ j)) {Nm : ∀ j, (F →+* ℂ) → S j → ℝ} {M : ∀ j, Submodule (𝓞 F) (S j)}
  (hM : ∀ j, j ≤ T → Nonempty (LatFrame (Nm j) (M j))) (hle : ∀ j ≤ T, G.global j ≤ LinearMap.range (ψ j))
  (h0 : LinearMap.range (ψ 0) ≤ G.global 0) (k : Consts)
namespace GlobalTheory.CompHS
theorem _root_.solution {j : ℕ} (hj : j ≤ T) (s : S j) : (dataEquiv G T hT ψ hψ hM hle h0 k hj s).1 = ψ j s :=
  (apply_invIf _ (hψ j) _ _).symm.trans (congrArg _ ((equivIf (ψ j) (hψ j) _ hj).apply_symm_apply s))
end GlobalTheory.CompHS
