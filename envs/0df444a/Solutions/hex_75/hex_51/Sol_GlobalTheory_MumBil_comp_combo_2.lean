-- Prove2me | solution 2 for GlobalTheory.MumBil.comp_combo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:49:50.560484+00:00
-- url     : https://prove2.me/submissions/9d82d8ea-5bf9-42a4-8a6a-d7597b46f927

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Theorems.hex_10.hex_cb.Thm_GlobalTheory_MumBil_cPoint_zsmul
import Theorems.hex_93.hex_31.Thm_GlobalTheory_MumBil_cPoint_sum
import Theorems.hex_03.hex_e9.Thm_GlobalTheory_MumBil_comp_zpow
import Theorems.hex_1d.hex_4e.Thm_GlobalTheory_MumBil_comp_prod
import Theorems.hex_f1.hex_b1.Thm_GlobalTheory_MatrixPower_comp_prod
import Theorems.hex_14.hex_d5.Thm_GlobalTheory_PowMatrixLinear_comp_prod
import Theorems.hex_55.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_comp_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.MumBil
theorem _root_.solution {T T' : Over (Spec (CommRingCat.of R))} (ρ : T' ⟶ T) {r : ℕ} (p : Fin r → (T ⟶ D.P.A))
    (m : Fin r → ℤ) (y : Fin r → D.X) (hp : ∀ k, ρ ≫ p k = DVR.cP D T' (y k)) :
    ρ ≫ ∏ k, p k ^ m k = DVR.cP D T' (∑ k, m k • y k) := by
  rw [comp_prod, cPoint_sum]
  exact Finset.prod_congr rfl fun k _ => by rw [comp_zpow, hp, cPoint_zsmul]
end GlobalTheory.MumBil
