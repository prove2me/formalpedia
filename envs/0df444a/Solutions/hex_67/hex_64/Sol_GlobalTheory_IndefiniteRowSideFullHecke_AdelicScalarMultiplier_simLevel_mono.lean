-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:58.609951+00:00
-- url     : https://prove2.me/submissions/4a92c3fc-99bd-48ec-9e66-2a1ec09cee4f

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier
theorem _root_.solution {E : Type} [Field E] [NumberField E]
    {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
    [Module (𝓞 E) W] (h : LinearMap.BilinMap ℚ W E) (ξ : E) (Λ : Submodule (𝓞 E) W)
    {I J : Ideal (𝓞 E)} (hIJ : I ≤ J) : simLevel h ξ Λ I ≤ simLevel h ξ Λ J := by
  rintro g ⟨hg, h1, h2⟩
  refine ⟨hg, h1, fun x hx => AddSubgroup.closure_mono ?_ (h2 x hx)⟩
  rintro t ⟨z, hz, y, hy, rfl⟩
  exact ⟨z, hz, y, Submodule.smul_mono_left hIJ hy, rfl⟩
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier
