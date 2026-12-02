-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isPhiModule_quot
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:18:50.391161+00:00
-- url     : https://prove2.me/submissions/0d7c6fa2-fb9a-43e4-863b-8e330db8b7c8

import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
theorem _root_.solution {Φ : M →ₛₗ[φ] M} (hΦ : IsPhiModule Φ) {N : Submodule R M}
    (h : IsStable Φ N) [Module.IsTorsionFree R (M ⧸ N)] : IsPhiModule (quot Φ N h)  := by
  unfold IsPhiModule at hΦ ⊢
  rw [eq_top_iff]
  have h1 : Submodule.map N.mkQ (Submodule.span R (Set.range Φ)) = ⊤ := by
    rw [hΦ, Submodule.map_top, Submodule.range_mkQ]
  rw [Submodule.map_span] at h1
  rw [← h1]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨N.mkQ x, rfl⟩

