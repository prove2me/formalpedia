-- Prove2me | solution 1 for GlobalTheory.PolGen.eq_zero_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:19.322357+00:00
-- url     : https://prove2.me/submissions/275240c7-d193-4755-b8bc-3ce7dfb1ae8c

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegral
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.RealMult
open GlobalTheory GlobalTheory.PolGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PolGen
theorem _root_.solution {F : Type} [Field F] [NumberField F] (D : F)
    (h : ∀ a : 𝓞 F, Algebra.trace ℚ F ((a : F) * D) = 0) : D = 0 := by
  by_contra hD
  have halg : IsAlgebraic ℤ D⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, hm, hint⟩ := halg.exists_integral_multiple
  have h1 : Algebra.trace ℚ F ((m • D⁻¹) * D) = 0 := h ⟨m • D⁻¹, hint⟩
  have e : (m • D⁻¹) * D = algebraMap ℚ F (m : ℚ) := by
    rw [zsmul_eq_mul, mul_assoc, inv_mul_cancel₀ hD]; simp
  rw [e, Algebra.trace_algebraMap, nsmul_eq_mul] at h1
  have h2 : (Module.finrank ℚ F : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h3 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  exact mul_ne_zero h2 h3 h1
end GlobalTheory.PolGen
