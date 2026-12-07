-- Prove2me | solution 1 for GlobalTheory.ConeSmallCT.eventually_mem_ball_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:51.828261+00:00
-- url     : https://prove2.me/submissions/1c4baa1c-9914-4b4a-b577-c357ac306272

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuation
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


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
open GlobalTheory GlobalTheory.ConeSmallCT
namespace GlobalTheory.ConeSmallCT
theorem _root_.solution {s₀ s : ℂ} {r : ℝ} (hs : s ∈ Metric.ball s₀ r) :
    ∀ᶠ z in 𝓝[≠] s, z ∈ Metric.ball s₀ r ∧ z ≠ s₀ := by
  refine Filter.Eventually.and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hs)) ?_
  by_cases h : s = s₀
  · rw [← h]; exact eventually_mem_nhdsWithin
  · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
end GlobalTheory.ConeSmallCT
