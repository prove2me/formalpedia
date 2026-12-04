-- Prove2me | solution 2 for GlobalTheory.T.exists_integer_of_algebraMap_mem_adelesFiniteMultiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:02:00.573222+00:00
-- url     : https://prove2.me/submissions/5a09337c-c1a3-4fdf-8a9d-7f5f9b554a07

import Mathlib
import Definitions.hex_f7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultiple
import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultipleStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_HeckeExtend_exists_int_of_mem_intF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (y : F) (m : ℕ), 0 < m →
    algebraMap F (AF F) y ∈ intF F m → ∃ r : 𝓞 F, y = m * r := by
  first | exact @GlobalTheory.HeckeExtend.exists_int_of_mem_intF | exact GlobalTheory.HeckeExtend.exists_int_of_mem_intF | (intros; apply GlobalTheory.HeckeExtend.exists_int_of_mem_intF <;> assumption)
end _root_.GlobalTheory.T
