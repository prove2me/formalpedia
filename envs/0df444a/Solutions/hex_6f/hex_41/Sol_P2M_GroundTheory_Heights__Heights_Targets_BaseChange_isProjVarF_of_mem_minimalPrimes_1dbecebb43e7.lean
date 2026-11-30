-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:15.658934+00:00
-- url     : https://prove2.me/submissions/9d0d25d8-11fd-4a11-be5e-314f9c59b0df

import Mathlib
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5a.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChangeMinimal
import Definitions.hex_3b.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsBaseChangeRelabel
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_1d.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_isMultiHomogIdeal_of_mem_minimalPrimes_1a5a33e9bb16
import Theorems.hex_a5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomogIdeal_map_e1ed5f7bf88c
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiProjPrime_iff_a67b98d88a86
import Theorems.hex_83.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChangeMin_comap_of_mem_minimalPrimes_map_9e10c22ffe7b
import Theorems.hex_93.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChangeMin_ringKrullDim_of_mem_minimalPrimes_map_303b41c8c7e9
import Theorems.hex_51.hex_be.Thm_ReciprocityTheory_AnForm_R_BaseChangeC_comap_of_mem_minimalPrimes_map
import Theorems.hex_54.hex_b6.Thm_ReciprocityTheory_AnForm_R_BaseChangeC_ringKrullDim_of_mem_minimalPrimes_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
noncomputable section
universe u u' v w
open GroundTheory.Heights₂.Heights.Targets.BaseChange
variable {F : Type*} [Field F] {F' : Type*} [Field F'] [Algebra F F'] {K : Type*} [Fintype K]
  {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.BaseChange
theorem _root_.solution {V : Ideal (MRingOver F ι)} {n : ℕ} (hV : IsProjVarF V n)
    {W : Ideal (MRingOver F' ι)}
    (hW : W ∈ (V.map (MvPolynomial.map (algebraMap F F'))).minimalPrimes) : IsProjVarF W n := by
  classical
  have := hV.1.1
  have hc := BaseChangeMin.comap_of_mem_minimalPrimes_map V W hW
  have hVo : NumbersDVR.IsMultiProjPrime V := (Objects.isMultiProjPrime_iff V).mpr hV.1
  have hJ : NumbersDVR.IsMultiHomogIdeal (V.map (MvPolynomial.map (algebraMap F F'))) :=
    FieldNumbers.isMultiHomogIdeal_map hVo.multiHomog
  have hWo : NumbersDVR.IsMultiProjPrime W := by
    refine ⟨hW.1.1, FieldNumbers.PFContracted.isMultiHomogIdeal_of_mem_minimalPrimes hJ hW, ?_⟩
    intro k
    obtain ⟨i, hi⟩ := hVo.relevant k
    refine ⟨i, fun hX => hi ?_⟩
    rw [← hc, Ideal.mem_comap, MvPolynomial.map_X]
    exact hX
  refine ⟨(Objects.isMultiProjPrime_iff W).mp hWo, ?_⟩
  rw [BaseChangeMin.ringKrullDim_of_mem_minimalPrimes_map V W hW]
  exact hV.2
end GroundTheory.Heights₂.Heights.Targets.BaseChange
