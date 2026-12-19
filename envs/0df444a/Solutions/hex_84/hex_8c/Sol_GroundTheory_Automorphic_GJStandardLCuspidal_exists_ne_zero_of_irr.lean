-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.exists_ne_zero_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:36.54425+00:00
-- url     : https://prove2.me/submissions/1335bb71-7ab4-4b4c-aaca-5df14d5d68d6

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hirr : ρ.IsIrreducible) : ∃ u : V, u ≠ 0 := by
  by_contra h
  push Not at h
  have hs : IsSimpleOrder (Subrepresentation ρ) := hirr
  have e : (⊥ : Subrepresentation ρ) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    show (⊥ : Submodule ℂ V) = ⊤
    exact eq_top_iff.2 fun y _ => (Submodule.mem_bot ℂ).2 (h y)
  exact bot_ne_top e
end GroundTheory.Automorphic.GJStandardLCuspidal
