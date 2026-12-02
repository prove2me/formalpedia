-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSections_mpr_of_first_7dfe06599b26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:33:17.931227+00:00
-- url     : https://prove2.me/submissions/f8e7ac09-0106-427d-9d5e-410b1ff0c92e

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
import Theorems.hex_b7.hex_01.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_map_aeval_int_e5acd9e3e67b
import Theorems.hex_df.hex_57.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_monomial_mem_chartLat_ff3561257d92
import Theorems.hex_59.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_conePoints_cdac442ac8de
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176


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
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open SmallSectionsEquivalence
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace SmallSections
theorem _root_.solution (hA : GroundTheory.Heights₂.Heights.SmallSections.Statement) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSections.Statement := by
  intro ι _ _ n P D G Γ N hN τ
  refine ⟨fun μ hμ ↦ monomial_mem_chartLat D τ μ hμ, ?_⟩
  intro F hF hsmall g h dg dh hg hh hd hval
  have hx : (fun j ↦ funFieldEquiv P ((toObjects D).elt j)) = D.x :=
    funext fun j ↦ RingEquiv.apply_symm_apply _ _
  have hmk : P.mkF g = aeval (toObjects D).elt F * P.mkF h := by
    apply (funFieldEquiv P).injective
    have e1 := map_aeval_int (instA := inferInstance) (funFieldEquiv P) (toObjects D).elt F
    rw [map_mul, funFieldEquiv_mkF, funFieldEquiv_mkF, e1, hx]
    exact hval
  obtain ⟨h1, h2⟩ := (hA ι n P (toObjects D)).2 N hN G.d G.g G.isFormSystem Γ.r Γ.f Γ.δ
    Γ.isHomogGenerators τ F hF g h hmk
  refine ⟨fun c hc ↦ h1 c hc, h2 fun w hw ↦ hsmall w ?_⟩
  rw [← AddBlockEq.addBlockEquiv_symm_conePoints]
  exact hw
end SmallSections
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
