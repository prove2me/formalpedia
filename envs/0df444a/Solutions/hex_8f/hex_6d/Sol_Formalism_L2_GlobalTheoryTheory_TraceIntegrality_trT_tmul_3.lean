-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.trT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:42:08.632485+00:00
-- url     : https://prove2.me/submissions/9342c816-c255-4e03-9f4d-572866722850

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem solution {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (a : E) (r : R) :
    trT F E R (a ⊗ₜ r) = algebraMap F R (Algebra.trace F E a) * r := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold trT; try unfold algebraMap; try unfold Algebra.trace; first | rfl | ring | abel | norm_num | simp_all | grind)
