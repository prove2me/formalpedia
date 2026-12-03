-- Prove2me | solution 1 for GlobalTheory.EmbChart.isSplitIdem_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:41.869333+00:00
-- url     : https://prove2.me/submissions/4b869995-54b3-46a3-a913-81b5cc819a0e

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_e6.hex_b0.Thm_GlobalTheory_EmbChart_idem_mul
import Theorems.hex_d2.hex_9c.Thm_GlobalTheory_EmbChart_compFin_idem
import Theorems.hex_27.hex_16.Thm_GlobalTheory_EmbChart_cA_idem
import Theorems.hex_ff.hex_7c.Thm_GlobalTheory_AdelicU_splitIdem_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EmbChart
open GlobalTheory.AdelicU
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.EmbChart
theorem _root_.solution (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) : IsSplitIdem D (idem τ) := by
  refine ⟨?_, ?_, v, atPlace v 1, ⟨singleFin v 1, rfl, evalV_singleFin_self v 1, fun u hu => evalV_singleFin_ne hu 1⟩,
    ?_⟩
  · rw [idem_mul, compFin_idem, splitIdem_mul_self]; rfl
  · rw [idem_mul, cA_idem, compFin_tensAt, mul_sub, mul_one, splitIdem_mul_self, sub_self, LinearMap.map_zero]
  · rw [cA_idem, idem, ← LinearMap.map_add, add_sub_cancel]; rfl
end GlobalTheory.EmbChart
