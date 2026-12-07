-- Prove2me | solution 2 for GlobalTheory.T.module_finite_frameLatticeForms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:00:54.489466+00:00
-- url     : https://prove2.me/submissions/1a7aac27-70b7-4b2d-9ced-359f73db2b23

import Mathlib
import Definitions.hex_d6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFiniteFrameLatticeForms
import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFiniteFrameLatticeFormsStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_53.hex_b7.Thm_GlobalTheory_ExpFrame_Frame_finite_latticeForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Frame l ι N) (mu : ι → ℕ → ℕ) (jK : F.K →* alg F.O N mu), F.Ok → Module.Finite F.O (Forms F.O (A := alg F.O N mu) F.Γ jK (NablaT F.O N mu)) := by
  first
  | exact GlobalTheory.ExpFrame.Frame.finite_latticeForms
  | (intros; exact GlobalTheory.ExpFrame.Frame.finite_latticeForms)
  | (apply GlobalTheory.ExpFrame.Frame.finite_latticeForms <;> first | assumption | infer_instance)
