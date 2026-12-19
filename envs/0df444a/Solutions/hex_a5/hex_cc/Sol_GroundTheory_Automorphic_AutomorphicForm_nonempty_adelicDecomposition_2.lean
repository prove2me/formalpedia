-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.nonempty_adelicDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:35:02.914404+00:00
-- url     : https://prove2.me/submissions/0614214d-b130-40bc-a973-df834d924c18

import Mathlib
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Theorems.hex_9c.hex_c4.Thm_GroundTheory_Automorphic_AdelicGLn_nonempty_tensorDecomposition
import Theorems.hex_1f.hex_13.Thm_GroundTheory_Automorphic_GKTensor_GKLModule_nonempty_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module Filter IsDedekindDomain NumberField GKTensor RestrictedTensor
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Mx : AdelicGKModule K n V) (hirr : Mx.IsIrreducible) (hadm : Mx.IsAdmissible) :
    Nonempty (AdelicDecomposition Mx) := by
  obtain ⟨D⟩ := Mx.nonempty_decomposition hirr hadm
  obtain ⟨T⟩ := AdelicGLn.nonempty_tensorDecomposition D.isAdmissible₂ D.isIrreducible₂
  exact ⟨⟨D, T⟩⟩
end GroundTheory.Automorphic.AutomorphicForm
