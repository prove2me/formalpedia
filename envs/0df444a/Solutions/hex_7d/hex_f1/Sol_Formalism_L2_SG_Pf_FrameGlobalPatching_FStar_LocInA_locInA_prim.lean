-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:37:38.695577+00:00
-- url     : https://prove2.me/submissions/1eb2c431-f365-4caf-9b1b-febe92fdaf56

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_63.hex_e6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_spanO_mem
import Theorems.hex_9d.hex_07.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_mem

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
variable {abelian₂ Lam' : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam' ↔ e.symm x ∈ abelian₂)
include hL
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution {ι : Type} (v : ι → V) (h : H.Prim abelian₂ v) : H.Prim Lam' (fun i => e (v i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => locInA_mem e hL (v a) (h1 a), ?_, ?_⟩
  · first
      | exact h2.map' (e : V →ₗ[E] V) (LinearEquiv.ker e)
      | exact h2.map' (e : V →ₗ[E] V) (LinearMap.ker_eq_bot.2 e.injective)
  · intro x hx hxs
    have hs : e.symm x ∈ Submodule.span E (Set.range v) :=
      locInA_span_mem e.symm (fun i => e (v i)) v (fun i => e.symm_apply_apply (v i)) hxs
    have h5 := locInA_spanO_mem e v (h3 _ ((hL x).1 hx) hs)
    rwa [LinearEquiv.apply_symm_apply] at h5
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
