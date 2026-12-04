-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:19.407613+00:00
-- url     : https://prove2.me/submissions/4087bca7-4632-4193-abdb-11b6e2409a96

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA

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
theorem _root_.solution (x : V) (hx : x ∈ abelian₂) : e x ∈ Lam' := (hL _).2 (by rwa [LinearEquiv.symm_apply_apply])
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
