-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.cone_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:24.997481+00:00
-- url     : https://prove2.me/submissions/2902d9f5-1f69-405e-839c-a74fdb09899d

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_82.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPointIdealIffEvalCoordsZero
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_fd.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinimalPrimesMap
import Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
import Theorems.hex_72.hex_07.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_cone_of_isMultiHomog
import Theorems.hex_ff.hex_39.Thm_GlobalTheory_OrderNorm_finsum_eq_sum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_b9.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_coeff_sum_C_mul_prod_X_pow_6099e2d14792
import Theorems.hex_f5.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_weightedHomogeneousComponent_mem_of_isMultiHomogIdeal_91ec1ac4e335
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime divSupp multAt)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.CycleRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} [IsIntegral X] {i : X ⟶ MP ℤ m n}
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.OrbitChartMult
variable {D : Type} [CommRing D] (ε : Pol n →+* D)
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {P : Ideal (Pol n)} (hh : IsMultiHomogIdeal P)
    (hP : ∀ (s : Pol n) (a : Fin (m + 1) → ℕ), IsMultiHomog s a → (s ∈ P ↔ ε s = 0)) (F : Pol n) :
    cone ε F = 0 ↔ F ∈ P := by
  classical
  have hfin := weightedHomogeneousComponent_finsupp (w := coordDeg n) F
  set S := hfin.toFinset
  have hsum : F = ∑ e ∈ S, weightedHomogeneousComponent (coordDeg n) e F := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent (w := coordDeg n) F, finsum_eq_sum _ hfin]
  have hcomp : ∀ e, IsMultiHomog (weightedHomogeneousComponent (coordDeg n) e F) e := fun e =>
    (geoMultiHomog_iff _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hcone : cone ε F = ∑ e ∈ S, C (ε (weightedHomogeneousComponent (coordDeg n) e F)) *
      ∏ k, MvPolynomial.X k ^ e k := by
    conv_lhs => rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun e _ => cone_of_isMultiHomog ε (hcomp e)
  constructor
  · intro h0
    rw [hsum]
    refine Ideal.sum_mem _ fun e he => (hP _ e (hcomp e)).2 ?_
    have := coeff_sum_C_mul_prod_X_pow S (fun e => ε (weightedHomogeneousComponent (coordDeg n) e F)) he
    rw [← hcone, h0, coeff_zero] at this
    exact this.symm
  · intro hF
    rw [hcone]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [(hP _ e (hcomp e)).1 (weightedHomogeneousComponent_mem_of_isMultiHomogIdeal hh hF e), C_0, zero_mul]
end GlobalTheory.CompanionTheory.MixZ.CycleRat
