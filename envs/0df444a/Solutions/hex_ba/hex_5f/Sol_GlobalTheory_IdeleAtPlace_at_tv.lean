-- Prove2me | solution 1 for GlobalTheory.IdeleAtPlace.at_tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:10.709255+00:00
-- url     : https://prove2.me/submissions/e7552129-1e62-433f-bfae-0dba88338cce

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValue
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_IdeleAtPlace_tv_sub_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleAtPlace
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.IdeleAtPlace
theorem _root_.solution (w₀ : InfinitePlace F) (ξ : E) : At (evI F) (tv w₀ ξ - 1) := by
  intro u hu
  have h1 : u.1 = 0 :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact hu)
  rw [tv_sub_one, TensorProduct.smul_tmul']
  have : u • idem w₀ = 0 := by
    rw [smul_eq_mul]
    refine Prod.ext ?_ ?_
    · show u.1 * (idem w₀).1 = 0
      rw [h1, zero_mul]
    · show u.2 * 0 = 0
      rw [mul_zero]
  rw [this, TensorProduct.zero_tmul]
end GlobalTheory.IdeleAtPlace
