-- Prove2me | solution 2 for GlobalTheory.PsiNormCoord.norm_unit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:23:21.549939+00:00
-- url     : https://prove2.me/submissions/aa260fa2-0d18-4371-afdb-e16782fbc5b6

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastMore
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormPsiPullLocalRingsOfIntegersStatement
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiNormIff
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_ab.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueFractionRingOfPsiCoord
import Definitions.hex_55.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiCoordinateNormChartEqCoordinateNormPadicDVR
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_9a.hex_cd.Thm_GlobalTheory_Ex_IntVal_norm_unit
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit
import Theorems.hex_66.hex_53.Thm_GlobalTheory_UnitTheta_norm_unit
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit
import Theorems.hex_24.hex_65.Thm_GlobalTheory_ZH_PsiForm_norm_unit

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
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiNormCoord
open Formalism.L2.Pj
variable {R : Type} [CommRing R] [IsDomain R]
theorem _root_.solution {S C : Type} [CommRing S] [NormedField C] (f : S →+* C) (hf : ∀ a, ‖f a‖ ≤ 1) (u : Sˣ) :
    ‖f u‖ = 1 := by
  have h1 := hf u
  have h2 := hf (↑u⁻¹ : S)
  have h3 : ‖f u‖ * ‖f (↑u⁻¹ : S)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h4 : 0 ≤ ‖f u‖ := norm_nonneg _
  have h5 : 0 ≤ ‖f (↑u⁻¹ : S)‖ := norm_nonneg _
  nlinarith [mul_le_mul h1 h2 h5 zero_le_one]
