-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.exists_nat_latG_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:00:55.41375+00:00
-- url     : https://prove2.me/submissions/6049e7ec-1b9d-4443-b8b1-afdbcd67614c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_73.hex_93.Thm_GlobalTheory_IdeleTate_Count_mem_latG
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_IdeleTate_Count_smul_mem_ord
import Theorems.hex_f4.hex_66.Thm_GlobalTheory_IdeleTate_Count_exists_common
import Theorems.hex_71.hex_66.Thm_GlobalTheory_IdeleTate_Count_exists_nat_ord
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_ThetaLatIndex_exists_common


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
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E)
namespace GlobalTheory.IdeleTate.Count
theorem _root_.solution : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ latG F E, c • y ∈ ord F E := by
  obtain ⟨n, hn, h⟩ := exists_common (ord F E).toAddSubgroup (fun j => bas F E j) fun i => exists_nat_ord _
  refine ⟨n, hn, fun y hy => ?_⟩
  rw [← (bas F E).sum_repr y, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_comm]
  exact smul_mem_ord (mem_latG.1 hy j) (h j)
end GlobalTheory.IdeleTate.Count
