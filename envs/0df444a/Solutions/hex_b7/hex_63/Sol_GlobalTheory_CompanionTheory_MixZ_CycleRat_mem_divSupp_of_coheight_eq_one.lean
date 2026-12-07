-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.mem_divSupp_of_coheight_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:13.860713+00:00
-- url     : https://prove2.me/submissions/5b66edf1-ca37-4b68-8080-42ee8fc12458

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
import Theorems.hex_37.hex_d1.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_specializes_iff
import Theorems.hex_8a.hex_c4.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_exists_point
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_coheight_eq_one_of_mem_minimalPrimes
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_CompanionTheory_MPDict_isMultiProjPrime_ptIdeal
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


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
variable [IsClosedImmersion i]
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {s : Pol n} {a : Fin (m + 1) → ℕ} (hsa : IsMultiHomog s a)
    (hs : s ∉ ptIdeal (i (genericPoint X))) {z : X} (hz : Order.coheight z = 1) (hsz : s ∈ ptIdeal (i z)) :
    ptIdeal (i z) ∈ divSupp (ptIdeal (i (genericPoint X))) s := by
  have hp := isMultiProjPrime_ptIdeal m n (i z)
  have := hp.1
  have hPz : ptIdeal (i (genericPoint X)) ≤ ptIdeal (i z) :=
    (specializes_iff (i := i) _ _).1 (genericPoint_specializes z)
  have hJ : ptIdeal (i (genericPoint X)) ⊔ Ideal.span {s} ≤ ptIdeal (i z) :=
    sup_le hPz ((Ideal.span_singleton_le_iff_mem _).2 hsz)
  obtain ⟨Q, hQ, hQz⟩ := Ideal.exists_minimalPrimes_le hJ
  have hh : IsMultiHomogIdeal Q :=
    Geo.isMultiHomogIdeal_of_mem_minimalPrimes (isMultiProjPrime_ptIdeal m n _).2.1 hsa hQ
  have hrel : IsRelevant Q := fun k => by
    obtain ⟨j, hj⟩ := hp.2.2 k
    exact ⟨j, fun h => hj (hQz h)⟩
  obtain ⟨y, rfl⟩ := exists_point (i := i) (W := Q) ⟨hQ.1.1, hh, hrel⟩ (le_sup_left.trans hQ.1.2)
  have hzy : y ⤳ z := (specializes_iff (i := i) _ _).2 hQz
  have hyz : y = z := by
    by_contra hne
    have hlt : z < y := lt_of_le_not_ge hzy fun e => hne (hzy.antisymm e).eq
    have h1 := Order.coheight_add_one_le hlt
    have h2 := coheight_eq_one_of_mem_minimalPrimes hs hQ
    rw [hz, h2] at h1
    exact absurd h1 (by decide)
  subst hyz
  exact ⟨hQ, hp.2.2⟩
end GlobalTheory.CompanionTheory.MixZ.CycleRat
