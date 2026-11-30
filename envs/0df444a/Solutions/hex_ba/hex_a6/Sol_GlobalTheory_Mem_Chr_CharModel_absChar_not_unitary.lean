-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.CharModel.absChar_not_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:28.5736+00:00
-- url     : https://prove2.me/submissions/eaf6690f-a76b-4008-bbd0-e6aafddbf3e9

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Theorems.hex_2e.hex_fd.Thm_GlobalTheory_Mem_Chr_CharModel_logNorm_local
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.Mem.Chr.CharModel
theorem _root_.solution : ¬ (absChar F 1).IsUnitary := by
  intro h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩
  have h1 := h (localIdele F v (atFin v (unif v)))
  change ‖Complex.exp (1 * logNorm F _)‖ = 1 at h1
  rw [logNorm_local v _ 1 (unif_spec v), one_mul, Complex.norm_exp_ofReal, Real.exp_eq_one_iff] at h1
  have h2 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℕ) := by exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v
  have := Real.log_pos h2
  push_cast at h1 this
  linarith
end GlobalTheory.Mem.Chr.CharModel
