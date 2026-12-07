-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.mult_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:00.989765+00:00
-- url     : https://prove2.me/submissions/6a7493ba-ca9f-4b42-ae35-85a0c491212f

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
import Theorems.hex_0f.hex_a9.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_ord_fnOf_of_isUnit
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
variable [IsClosedImmersion i] [IsLocallyNoetherian X]
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {M : HermLB (mpStr ℤ m n)} {A : HermLine (Bk n)} {r : (M.restr i).B.ι → X.functionFieldˣ}
    (hr : IsRatSec (M.restr i).B r) {f g : Pol n} (hf : ∀ c (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c), fnAt i c hc f ≠ 0)
    (hg : ∀ c (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c), fnAt i c hc g ≠ 0) (hRat : RatOf M A r f g) (z : X) :
    ∃ (c : ∀ k, Bk n k) (hz : z ∈ i ⁻¹ᵁ mchart c) (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c),
      ((M.restr i).div hr).mult z = Scheme.ord (fnAt i c hc f) z - Scheme.ord (fnAt i c hc g) z := by
  obtain ⟨u, -, hu⟩ := hRat
  obtain ⟨b, hb⟩ := exists_chart M.isLB (i z)
  let c : ∀ k, Bk n k := fun k => ptChart (i z) k
  have hz : z ∈ i ⁻¹ᵁ mchart c := Set.mem_iInter.2 fun k => mem_ptChart (i z) k
  have hzb : z ∈ i ⁻¹ᵁ (M.B.U b ⊓ mchart c) := ⟨hb, hz⟩
  have hc : genericPoint X ∈ i ⁻¹ᵁ mchart c := gen_mem hz
  have hη : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b ⊓ mchart c) := gen_mem hzb
  refine ⟨c, hz, hc, ?_⟩
  have e := hu b c hc hη
  have hm : ((M.restr i).div hr).mult z = Scheme.ord ((r fun _ => b : X.functionFieldˣ) : X.functionField) z :=
    ((presents_divOfRatSec _ hr).isEqn (fun _ => b) z (Set.mem_iInter.2 fun _ => hb)).mult_eq
  have hv : IsUnit (i.app _ (u b c).val : Γ(X, i ⁻¹ᵁ (M.B.U b ⊓ mchart c))) := (u b c).isUnit.map (i.app _).hom
  have hv0 : fnOf _ hη (i.app _ (u b c).val) ≠ 0 := (hv.map (fnOf _ hη)).ne_zero
  rw [hm, ← e, Scheme.ord_mul (mul_ne_zero hv0 (Units.ne_zero _)) (hg c hc),
    Scheme.ord_mul hv0 (Units.ne_zero _), ord_fnOf_of_isUnit hzb hη hv]
  ring
end GlobalTheory.CompanionTheory.MixZ.CycleRat
