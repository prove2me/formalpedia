-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_spanO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:23.307782+00:00
-- url     : https://prove2.me/submissions/c2d43567-b6c0-4672-993a-e1a297aa9623

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution {ι : Type} (v : ι → V) {x : V}
    (hx : x ∈ Submodule.span M.L.O (Set.range v)) : e x ∈ Submodule.span M.L.O (Set.range fun i => e (v i)) := by
  have key : Submodule.span M.L.O (Set.range v) ≤
      (Submodule.span M.L.O (Set.range fun i => e (v i))).comap (eO e) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show e (v i) ∈ Submodule.span M.L.O (Set.range fun i => e (v i))
    exact Submodule.subset_span ⟨i, rfl⟩
  exact key hx
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
