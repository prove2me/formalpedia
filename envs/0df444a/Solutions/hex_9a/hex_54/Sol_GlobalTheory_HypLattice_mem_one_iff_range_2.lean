-- Prove2me | solution 2 for GlobalTheory.HypLattice.mem_one_iff_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:57:11.154481+00:00
-- url     : https://prove2.me/submissions/0c6ad44f-e545-4215-a70f-91732714aace

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
omit [NumberField E] [StarRing E]
theorem solution {x : E} :
    x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔ x ∈ (algebraMap (𝓞 E) E).range := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold FractionalIdeal; try unfold algebraMap; try unfold range; first | tauto | simp_all | grind | aesop)
