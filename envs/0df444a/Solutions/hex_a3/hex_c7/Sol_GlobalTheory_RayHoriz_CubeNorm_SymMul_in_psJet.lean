-- Prove2me | solution 1 for GlobalTheory.RayHoriz.CubeNorm.SymMul.in_psJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T06:26:30.845326+00:00
-- url     : https://prove2.me/submissions/6827bd24-0cd6-447b-bd26-8a8958c3f19e

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidFrameSymmetricRatioSeries
import Theorems.hex_5c.hex_34.Thm_GlobalTheory_RayHoriz_CubeNorm_SymMul_in_sum
import Theorems.hex_56.hex_54.Thm_GlobalTheory_RayHoriz_CubeNorm_SymMul_sumSer_psJet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz.CubeNorm
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayHoriz GlobalTheory.RayHoriz.CubeNorm GlobalTheory.RayHoriz.CubeNorm.SymMul
namespace GlobalTheory.RayHoriz.CubeNorm.SymMul
theorem _root_.solution {S : Type} [CommRing S] {ρ : Type} [Fintype ρ] [DecidableEq ρ] (m : ℕ) (k : Fin 2)
    (h : MvPowerSeries ρ S) :
    (jetIn k : Jet S ρ m →ₐ[S] Jet S (Fin 2 × ρ) m) (psJet m h) = psJet m (sumSer {k} h) := by
  rw [in_sum, sumSer_psJet]
end GlobalTheory.RayHoriz.CubeNorm.SymMul
