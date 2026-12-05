-- Prove2me | solution 1 for GlobalTheory.Published.ChernDegreeComplexModel.mass_fs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:09.184546+00:00
-- url     : https://prove2.me/submissions/a0974bd7-afc9-4bed-abae-422dc4bf093a

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Theorems.hex_69.hex_0b.Thm_GlobalTheory_Published_ArDegreeModel_isCInf_fs
import Theorems.hex_a3.hex_ae.Thm_GlobalTheory_Weight_chernPart_neg_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ChernDegreeComplexModel
variable (Y : Var ℂ)
theorem solution : 0 ≤ (fs Y (RingHom.id ℂ)).chernInt Y.dim Set.univ (fun _ => 1) := by
  have hneg : (fs Y (RingHom.id ℂ)).chernPart Y.dim (-1) = 0 :=
    Weight.chernPart_neg_eq_zero (isCInf_fs Y (RingHom.id ℂ)) (Weight.semiPosReg_fsBasis _ _ _ _ _)
  unfold Weight.chernInt
  rw [hneg]
  rw [MeasureTheory.Measure.restrict_zero, MeasureTheory.integral_zero_measure, sub_zero]
  exact MeasureTheory.integral_nonneg fun _ => zero_le_one
