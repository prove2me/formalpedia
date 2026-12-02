-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RecQOfRecursion_proof_ff7660ddc2d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:51.967405+00:00
-- url     : https://prove2.me/submissions/f5701605-a450-4b37-a648-95e437f57c6f

import Mathlib
import Definitions.hex_9e.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MemConePointsSpanX0
import Definitions.hex_45.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ImportsAlt
import Definitions.hex_34.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_GaussNormEqCoeffGaussNorm
import Definitions.hex_1d.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_FiniteSupportLogCoeffGaussNorm
import Definitions.hex_6b.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MemMinimalPrimesOfMemFundCycleSupport
import Definitions.hex_37.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsDivCycleGeneric
import Definitions.hex_6b.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PDivSuppHorizontalArithVar
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_c7.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_HeightMul
import Definitions.hex_52.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MahlerMul
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Theorems.hex_0a.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_ne_zero_of_isChowFormCycle_98bd857a68c7
import Theorems.hex_42.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_step_203b02825f9e
import Theorems.hex_76.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_horizontal_0e5727bbd888
import Theorems.hex_29.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_chowHeightMul_of_mahlerMul_2921a84f1e1b
import Theorems.hex_02.hex_14.Thm_P2M_GroundTheory_Heights__Heights_chowHt_zero_groups_eq_zero_bd0a7654af41
import Theorems.hex_90.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_mahlerMul_d866b4823dac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open RecQOfRecursion
namespace GroundTheory.Heights₂.Heights
namespace RecQOfRecursion
theorem _root_.solution (hSec : ChowFormSection.Statement)
    (hV : ObjectsChow.VertPartEq.Statement) (hC : ComplexFibreCycle.Statement)
    (hI : ConeIntegralPts.Statement) : RecQOfRecursion.Statement := by
  intro hRec n S hS hconj
  refine ⟨fun δ P f u hP hf hu => ?_, fun e δ P f u g d hP hf hu hg => ?_⟩
  · obtain ⟨h, hcyc⟩ := step hRec hSec hV hC hI S hS hconj hP hf hu
    rw [h, chowHt_zero_groups_eq_zero _ _ (ne_zero_of_isChowFormCycle hcyc), zero_add]
  · obtain ⟨h, hcyc⟩ := step hRec hSec hV hC hI S hS hconj hP hf hu
    rw [h, horizontal (chowHeightMul_of_mahlerMul mahlerMul) S hS hconj hP hf hu hg hcyc,
      IndefiniteRowSideFullHecke.ArithBezout.vertPart, ← add_sub_assoc,
      ← finsum_mem_add_distrib (ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite _ _)]
    congr 1
    refine finsum_mem_congr rfl fun W _ => ?_
    split_ifs <;> ring
end RecQOfRecursion
end GroundTheory.Heights₂.Heights
