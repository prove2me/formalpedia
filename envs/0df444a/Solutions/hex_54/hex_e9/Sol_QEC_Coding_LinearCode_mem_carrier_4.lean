-- Prove2me | solution 4 for QEC.Coding.LinearCode.mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:10:21.518634+00:00
-- url     : https://prove2.me/submissions/63f7228d-d2b8-4aa2-a744-d734720229ae

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Theorems.hex_79.hex_2f.Thm_QEC_Semantics_QuantumCode_mem_carrier

set_option autoImplicit false
open QEC
open QEC.Coding
universe u v w x
open QEC.Coding.LinearCode
variable {F : Type u} {ι : Type v} [Field F] [Fintype F] [Fintype ι]
theorem solution (C : LinearCode F ι) (x : Word F ι) :
    x ∈ C.carrier ↔ x ∈ (C : Submodule F (Word F ι)) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Word; first | tauto | simp_all | grind | aesop)
