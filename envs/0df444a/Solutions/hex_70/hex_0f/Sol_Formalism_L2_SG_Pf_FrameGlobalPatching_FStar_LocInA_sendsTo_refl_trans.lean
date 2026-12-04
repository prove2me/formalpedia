-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.sendsTo_refl_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:29.892603+00:00
-- url     : https://prove2.me/submissions/bdf04e70-03b3-4fbf-b41e-20fd121d9c26

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_df.hex_69.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_X
import Theorems.hex_b2.hex_68.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_mk_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf hX
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution (c₁ c₂ : E) (v₁ v₂ : V)
    (h : H.SendsTo (LinearEquiv.refl E (H.Wb t₁.f)).toLinearMap c₁ c₂ v₁ v₂) :
    H.SendsTo (LinearEquiv.refl E (H.Wb t₁.f)).toLinearMap c₁ c₂ v₁ (e v₂) := by
  intro x x₂ hx hx₂
  have hp : e.symm (x₂ : V) ∈ H.perp (H.X t₁.f) :=
    perp_map_symm H e hiso _ _ (locInA_X H e hiso t₁ hf) x₂.2
  have h1 := h x ⟨e.symm x₂, hp⟩ hx (by show e.symm (x₂ : V) = v₂; rw [hx₂, LinearEquiv.symm_apply_apply])
  rw [h1, ← locInA_mk_e H e hiso t₁ hX ⟨e.symm x₂, hp⟩ x₂ (e.apply_symm_apply _).symm]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
