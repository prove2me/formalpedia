-- Prove2me | solution 1 for GlobalTheory.BadCount.IdemCen.badElt_idem_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:13.457695+00:00
-- url     : https://prove2.me/submissions/02cd0f2a-d961-4041-bf8e-4bc94c830c45

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_BadCount_IdemCen_badElt_eq_sum
import Theorems.hex_ab.hex_c1.Thm_GlobalTheory_BadCount_IdemCen_fac_mul_self
import Theorems.hex_bc.hex_92.Thm_GlobalTheory_BadCount_IdemCen_fac_central
import Theorems.hex_0c.hex_5b.Thm_GlobalTheory_BadCount_IdemCen_tens_fac_mul_of_ne
import Theorems.hex_39.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tens_central_cbb464e8d5bd
import Theorems.hex_dc.hex_63.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tens_mul_c3492ccc8731


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.IdemCen
variable (D : D7)
attribute [local instance] GlobalTheory.BadCount.IdemCen.neZeroTypePrime
variable {D}
namespace GlobalTheory.BadCount.IdemCen
theorem _root_.solution : ∀ (D : D7) (k : Fin 2) (S : Finset (Tup D k)),
    badElt D k S * badElt D k S = badElt D k S ∧ ∀ a, badElt D k S * a = a * badElt D k S := by
  intro D k S
  rw [badElt_eq_sum]
  refine ⟨?_, fun a => ?_⟩
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_eq_single_of_mem t ht fun t' _ hne => tens_fac_mul_of_ne k (Ne.symm hne),
      Formalism.BasicNotions.Examples₂.NZ.tens_mul]
    exact congrArg _ (funext fun kv => fac_mul_self k t kv)
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ =>
      Formalism.BasicNotions.Examples₂.NZ.tens_central _ (fun kv b => fac_central k t kv b) a
end GlobalTheory.BadCount.IdemCen
