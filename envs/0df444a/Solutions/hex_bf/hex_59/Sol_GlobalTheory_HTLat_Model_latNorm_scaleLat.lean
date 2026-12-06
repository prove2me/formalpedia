-- Prove2me | solution 1 for GlobalTheory.HTLat.Model.latNorm_scaleLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:05.3894+00:00
-- url     : https://prove2.me/submissions/9907661a-ea96-4517-bf1a-a8622b68e048

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_fd.hex_f0.Thm_GlobalTheory_HTLat_latNorm_smul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.Model
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {N : ℕ}
  (v : Valuation C ℝ≥0)
namespace GlobalTheory.HTLat.Model
theorem _root_.solution (La : Submodule O U) {a : C} (ha : a ≠ 0) (x : U) :
    latNorm v (scaleLat a La) x = v a⁻¹ * latNorm v La x := by
  rw [← latNorm_smul v La (inv_ne_zero ha), latNorm, latNorm]
  congr 1
  ext r
  constructor
  · rintro ⟨b, ⟨_, ⟨y, hy, rfl⟩, h⟩, rfl⟩
    refine ⟨b, ⟨y, hy, ?_⟩, rfl⟩
    change b • a • y = x at h
    change b • y = a⁻¹ • x
    rw [← h, smul_comm b a, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rintro ⟨b, ⟨y, hy, h⟩, rfl⟩
    refine ⟨b, ⟨a • y, ⟨y, hy, rfl⟩, ?_⟩, rfl⟩
    change b • y = a⁻¹ • x at h
    change b • a • y = x
    rw [smul_comm b a, h, smul_smul, mul_inv_cancel₀ ha, one_smul]
end GlobalTheory.HTLat.Model
