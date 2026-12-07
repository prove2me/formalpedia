-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.mem_lieLeviPar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:04.695487+00:00
-- url     : https://prove2.me/submissions/2e3fa408-7bbc-410a-ad12-fd56b00b6e1a

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures
open scoped NNReal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α α' : Type*} [LinearOrder α] [LinearOrder α'] (γ : Fin n → α) (δ : Fin n → α')
variable {F n γ δ}
theorem solution {A : Matrix (Fin n) (Fin n) F} :
    A ∈ lieLeviPar F n γ δ ↔ ∀ i j, ¬ (γ i = γ j ∧ ¬ δ j < δ i) → A i j = 0 := by 
  exact Iff.rfl
