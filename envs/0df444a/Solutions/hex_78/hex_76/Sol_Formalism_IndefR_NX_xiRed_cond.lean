-- Prove2me | solution 1 for Formalism.IndefR.NX.xiRed_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:36.219853+00:00
-- url     : https://prove2.me/submissions/a38b34b6-5b4a-46b0-bc59-baa3efb62396

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_23.hex_dc.Thm_Formalism_IndefR_NX_exists_zmod_residue
import Theorems.hex_1c.hex_4b.Thm_Formalism_IndefR_NX_imaginary_generator_mul_denominator
import Theorems.hex_28.hex_d7.Thm_Formalism_IndefR_NX_g_mem_pG
import Theorems.hex_50.hex_6b.Thm_Formalism_IndefR_NX_xiDen_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)
namespace Formalism.IndefR.NX
theorem _root_.solution (kv : Σ k : Fin 2, D.nd.PlG k) :
    ∃ x : ZMod (D.host.g kv.1), ∃ a c : 𝓞 D.host.E, c ∉ (pG D kv).asIdeal ∧ (a : D.host.E) = D.host.xi0 * c ∧
      ((x.val : 𝓞 D.host.E) * c - a) ∈ (pG D kv).asIdeal := by
  classical
  have : (pG D kv).asIdeal.IsMaximal := (pG D kv).isMaximal
  let _ : Field (𝓞 D.host.E ⧸ (pG D kv).asIdeal) := Ideal.Quotient.field _
  have hc := xiDen_not_mem D kv
  have hcq : Ideal.Quotient.mk (pG D kv).asIdeal (xiDen D) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨x, hx⟩ := exists_zmod_residue (D.host.g kv.1) (D.host.g_prime kv.1) (pG D kv) (D.nd.g_split kv.1)
    (g_mem_pG D kv) (Ideal.Quotient.mk (pG D kv).asIdeal (-1) * (Ideal.Quotient.mk (pG D kv).asIdeal (xiDen D))⁻¹)
  refine ⟨x, -1, xiDen D, hc, ?_, ?_⟩
  · have h1 := imaginary_generator_mul_denominator D
    push_cast
    exact h1.symm
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx, mul_assoc, inv_mul_cancel₀ hcq, mul_one, sub_self]
end Formalism.IndefR.NX
