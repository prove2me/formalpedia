-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsCuspPeterssonPairing_sectionDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T13:05:48.278575+00:00
-- url     : https://prove2.me/submissions/1da5751d-bc7b-4523-bc8c-a4fd6927fb83

import Definitions.hex_94.hex_a6.Def_QEC_Coding_ExpanderCodes_LPSCosetSectionDomain
import Definitions.hex_c8.hex_63.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonPositive
import Definitions.hex_44.hex_bf.Def_QEC_Coding_ExpanderCodes_LPSGamma0PeterssonDomain
import Theorems.hex_ce.hex_01.Thm_QEC_Coding_TannerLiftedProduct_lpsGamma0CosetSection_mk
import Theorems.hex_2c.hex_8e.Thm_QEC_Coding_TannerLiftedProduct_lpsGamma0Petersson_translate_integrable
import Theorems.hex_66.hex_d1.Thm_QEC_Coding_TannerLiftedProduct_lpsCuspPeterssonTrace_sectionSum
import Theorems.hex_24.hex_e1.Thm_QEC_Coding_TannerLiftedProduct_lpsCosetSectionDomain_integral
import Theorems.hex_6a.hex_2d.Thm_QEC_Coding_TannerLiftedProduct_lpsEffectiveMeasurableEmbedding
import Theorems.hex_05.hex_f2.Thm_QEC_Coding_TannerLiftedProduct_lpsGamma0Domain_finiteIndex


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ENNReal Pointwise
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) [NeZero N]
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    lpsCuspPeterssonPairing N f g =
      ∫τ in lpsCosetSectionDomain (lpsEffectiveGamma0 N) (lpsGamma0CosetSection N), petersson 2 f g τ := by
  let : (lpsEffectiveGamma0 N).FiniteIndex := lpsGamma0Domain_finiteIndex N
  let : Fintype (lpsEffectiveModularGroup ⧸ lpsEffectiveGamma0 N) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  rw [lpsCosetSectionDomain_integral _ _ (lpsGamma0CosetSection_mk N) _
    (fun c => lpsGamma0Petersson_translate_integrable N f g _)]
  unfold lpsCuspPeterssonPairing
  simp_rw [lpsCuspPeterssonTrace_sectionSum,tsum_fintype]
  apply integral_finsetSum
  intro c _
  exact ((lpsEffectiveMeasurePreserving (lpsGamma0CosetSection N c)⁻¹).integrableOn_image
    (lpsEffectiveMeasurableEmbedding (lpsGamma0CosetSection N c)⁻¹)).mp
      (lpsGamma0Petersson_translate_integrable N f g _)
end QEC.Coding.TannerLiftedProduct
