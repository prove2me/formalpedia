-- Prove2me | solution 2 for GlobalTheory.TorRef.ChartMono.fac
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:44:11.538482+00:00
-- url     : https://prove2.me/submissions/405a8157-6b70-4aa0-a34e-6a16a97845ae

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombination
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_f0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizedFanTorsionRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartMono
theorem _root_.solution {G : Type} [CommGroup G] (x₁ x₂ x₃ y : G) (n₁ n₂ n₃ a : ℤ) :
    ((x₁ * y ^ n₁) * (x₂ * y ^ n₂)⁻¹ * (x₃ * y ^ n₃)⁻¹) ^ a = (x₁ * x₂⁻¹ * x₃⁻¹) ^ a * y ^ (a * (n₁ - n₂ - n₃)) := by
  rw [show (x₁ * y ^ n₁) * (x₂ * y ^ n₂)⁻¹ * (x₃ * y ^ n₃)⁻¹ = (x₁ * x₂⁻¹ * x₃⁻¹) * y ^ (n₁ - n₂ - n₃) by
    rw [mul_inv, mul_inv, zpow_sub, zpow_sub]; ac_rfl]
  rw [mul_zpow, ← zpow_mul, mul_comm (n₁ - n₂ - n₃) a]
