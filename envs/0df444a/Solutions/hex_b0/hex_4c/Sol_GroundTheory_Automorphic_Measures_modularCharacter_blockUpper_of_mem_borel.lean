-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.modularCharacter_blockUpper_of_mem_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:11:33.784549+00:00
-- url     : https://prove2.me/submissions/4af62c1f-ee02-4239-9f1a-8986b09480cd

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_7f.hex_c2.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper
import Theorems.hex_d4.hex_d6.Thm_GroundTheory_Automorphic_Measures_det_adLie_of_mem_borel
import Theorems.hex_07.hex_f1.Thm_GroundTheory_Automorphic_Measures_modulus_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution (p : blockUpper F n β)
    (hp : (p : GL (Fin n) F) ∈ borel F n) :
    modularCharacter p = ∏ s : ParabolicIndex n β,
      modulus (((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) s.1.1 s.1.1) /
        modulus (((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) s.1.2 s.1.2) := by
  rw [modularCharacter_blockUpper, ← modulus_units, det_adLie_of_mem_borel p hp, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_mul, inv_apply_self_of_mem_borel F n hp, map_inv₀, div_eq_mul_inv]
end GroundTheory.Automorphic.Measures
