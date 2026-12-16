-- Prove2me | solution 1 for GlobalTheory.Desc.ChartSpan.isUnit_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:34:48.612335+00:00
-- url     : https://prove2.me/submissions/c1a4bec7-466f-4486-9da2-db4c0994bc04

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrimeStatement
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCoeffSpanSetSectionsFlatBaseChangeNormalStatement
import Definitions.hex_50.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCartierMultipleChartIffRegularCodimOneStatement
import Definitions.hex_70.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsChartEqSpan
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.ChartSpan
namespace GlobalTheory.Desc.ChartSpan
theorem _root_.solution (σ : Setup) (x : Sp σ.R) {s : σ.R} (hs : s ∉ x.asIdeal) : IsUnit (σ.ρ x s) := by
  have h := (σ.C x).centre
  rw [σ.hρ x] at h
  by_contra hu
  apply hs
  rw [← h]
  exact (mem_maximalIdeal _).2 hu
end GlobalTheory.Desc.ChartSpan
