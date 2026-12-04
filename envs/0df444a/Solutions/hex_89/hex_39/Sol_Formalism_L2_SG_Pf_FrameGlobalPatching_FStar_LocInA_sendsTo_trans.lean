-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.sendsTo_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:02.944212+00:00
-- url     : https://prove2.me/submissions/db599880-5a2f-4f88-9b1a-127a7c2e1697

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_69.hex_36.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_q_mk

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
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂') (c₁ c₂ : E) (v₁ v₂ : V)
    (h : H.SendsTo φ'.toLinearMap c₁ c₂ v₁ v₂) :
    H.SendsTo (φ'.trans (qE H e hiso hf')).toLinearMap c₁ c₂ v₁ (e v₂) := by
  intro x x₂ hx hx₂
  have hp : e.symm (x₂ : V) ∈ H.perp (H.X f₂') :=
    perp_map_symm H e hiso _ _ (locInA_X' H e hiso hf') x₂.2
  have h1 : c₁ • φ' (H.mkW t₁.f' x) = c₂ • H.mkW f₂' ⟨e.symm x₂, hp⟩ :=
    h x ⟨e.symm x₂, hp⟩ hx (by show e.symm (x₂ : V) = v₂; rw [hx₂, LinearEquiv.symm_apply_apply])
  show c₁ • qE H e hiso hf' (φ' (H.mkW t₁.f' x)) = c₂ • H.mkW f₃' x₂
  rw [← map_smul (qE H e hiso hf') c₁, h1, map_smul (qE H e hiso hf') c₂,
    locInA_q_mk H e hiso hf' ⟨e.symm x₂, hp⟩ x₂ (e.apply_symm_apply _).symm]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
