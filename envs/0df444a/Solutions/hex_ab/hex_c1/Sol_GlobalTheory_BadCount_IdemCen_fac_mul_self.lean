-- Prove2me | solution 1 for GlobalTheory.BadCount.IdemCen.fac_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:25.165131+00:00
-- url     : https://prove2.me/submissions/72d51a1c-dd9a-4989-9c22-9a9e2786067e

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
import Theorems.hex_29.hex_d6.Thm_GlobalTheory_BadCount_IdemCen_fac_self
import Theorems.hex_fa.hex_b0.Thm_GlobalTheory_BadCount_IdemCen_fac_ne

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
theorem _root_.solution (k : Fin 2) (t : Tup D k) (kv : Σ k : Fin 2, D.nd.PlG k) :
    fac D k t kv * fac D k t kv = fac D k t kv := by
  rcases kv with ⟨k', v⟩
  by_cases h : k' = k
  · subst h
    rw [fac_self, D.ntypes.eSer_idem]
  · rw [fac_ne k t ⟨k', v⟩ h, one_mul]
end GlobalTheory.BadCount.IdemCen
