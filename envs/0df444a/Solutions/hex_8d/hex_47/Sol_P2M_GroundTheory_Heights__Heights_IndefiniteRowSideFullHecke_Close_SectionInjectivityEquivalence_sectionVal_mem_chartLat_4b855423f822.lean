-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_sectionVal_mem_chartLat_4b855423f822
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T20:01:16.867411+00:00
-- url     : https://prove2.me/submissions/4ba35cc5-2878-4dc1-ae33-d43b32c3d01c

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
import Definitions.hex_6d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeChartMonomialNeZeroMore
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_ab.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsFormOfMemChartRing
import Definitions.hex_cf.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousAeval
import Definitions.hex_b3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LocalChangeOfVectorSpace
import Theorems.hex_08.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_mkF_div_chartPow_mem_0178262322fa
import Theorems.hex_97.hex_01.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_chartPow_add_3fb276ff3380
import Theorems.hex_0e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_mkF_eq_zero_iff_91580b64c057
import Theorems.hex_51.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_div_chartPow_95de0a7ff9a8
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mem_chartRing_iff_3fb103c644b9
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176
import Theorems.hex_47.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_toFun_1ac65f6dd72f
import Theorems.hex_d9.hex_93.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_mkF_eq_of_mem_c6a1a6b1f6e0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
theorem _root_.solution {P : ArithVariety n} {b : ι → ℤ} (σ : IntegralSection P b) (τ : ℕ)
    (a : ι → ℤ) (hb : ∀ k, b k = (τ : ℤ) * a k) : sectionVal σ ∈ chartLat (genPt P) a τ := by
  intro c hc
  have hlive : P.IsLive c := fun k hk ↦ hc k (by
    show val P (X ⟨k, c k⟩) = 0
    rw [← funFieldEquiv_mkF, (P.mkF_eq_zero_iff _).mpr hk, map_zero])
  obtain ⟨d, ε, ⟨δ, hε, hδ⟩, hmem⟩ := σ.regular c hlive
  have hmk := SectionSmall.mkF_eq_of_mem σ hmem
  have hX : P.mkF (chartMonomial c d) = P.chartPow c (fun k ↦ (d k : ℤ)) := by
    simp only [chartMonomial, map_prod, map_pow, ArithVariety.chartPow, zpow_natCast]
  have hXne : P.chartPow c (fun k ↦ (d k : ℤ)) ≠ 0 := by
    unfold ArithVariety.chartPow
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ fun h1 ↦ hlive k ((P.mkF_eq_zero_iff _).mp h1)
  have hδ' : (fun k ↦ (δ k : ℤ)) = b + fun k ↦ (d k : ℤ) := funext fun k ↦ hδ k
  have key : σ.toFun / P.chartPow c b = P.mkF ε / P.chartPow c (fun k ↦ (δ k : ℤ)) := by
    rw [hδ', chartPow_add P hlive, hmk, hX, mul_div_mul_right _ _ hXne]
  have hm := mkF_div_chartPow_mem hlive hε
  rw [← key, ← funFieldEquiv_mem_chartRing_iff, funFieldEquiv_div_chartPow, funFieldEquiv_toFun] at hm
  have hb' : -b = fun k ↦ -((τ : ℤ) * a k) := funext fun k ↦ by rw [Pi.neg_apply, hb k]
  rw [hb'] at hm
  exact hm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
