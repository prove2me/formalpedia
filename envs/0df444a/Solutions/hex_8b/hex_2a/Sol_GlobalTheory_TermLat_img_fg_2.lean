-- Prove2me | solution 2 for GlobalTheory.TermLat.img_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:18.594136+00:00
-- url     : https://prove2.me/submissions/3688e22e-a564-44b4-a7c1-57b9d56aef66

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace GlobalTheory.TermLat
theorem _root_.solution (g : V ≃ₗ[E] V) {Λ : Submodule M.L.O V} (h : Λ.FG) : (img g Λ).FG := h.map _
end GlobalTheory.TermLat
