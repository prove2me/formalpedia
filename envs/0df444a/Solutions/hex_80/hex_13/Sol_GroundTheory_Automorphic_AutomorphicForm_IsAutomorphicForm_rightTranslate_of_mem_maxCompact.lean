-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.rightTranslate_of_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:33:17.346633+00:00
-- url     : https://prove2.me/submissions/2645b34d-7655-4cab-8402-9e9122a8bde7

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Theorems.hex_ee.hex_9b.Thm_GroundTheory_Automorphic_AutomorphicForm_archPart_mem_archCompact
import Theorems.hex_98.hex_ac.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
namespace IsAutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : IsAutomorphicForm φ) {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact) :
    IsAutomorphicForm (rightTranslate k φ) := by
  rw [← infEmb_archPart_mul_finEmb_finPart k, rightTranslate_mul']
  exact (hφ.rightTranslate_finEmb _).rightTranslate_infEmb (archPart_mem_archCompact hk)
end IsAutomorphicForm
end GroundTheory.Automorphic.AutomorphicForm
