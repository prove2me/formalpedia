-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:59.365562+00:00
-- url     : https://prove2.me/submissions/9d047ea8-8274-49df-b415-fd7a57ba4dcc

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_7d.hex_f1.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_prim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
include hiso
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution {r : ℕ} (f : Fin (r + 1) → V) (T : F) (h : H.IsFrame abelian₂ r f T) :
    H.IsFrame Lam' r (fun a => e (f a)) T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨locInA_prim H e hL f h1, fun a b hab => ?_, ?_, h4, h5⟩
  · show H.h (e (f a)) (e (f b)) = 0
    rw [hiso]
    exact h2 a b hab
  · show H.h (e (f (Fin.last r))) (e (f (Fin.last r))) = -algebraMap F E T
    rw [hiso]
    exact h3
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
