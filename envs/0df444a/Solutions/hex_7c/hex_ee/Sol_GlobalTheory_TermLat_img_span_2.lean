-- Prove2me | solution 2 for GlobalTheory.TermLat.img_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:51.692309+00:00
-- url     : https://prove2.me/submissions/4a9904f6-6834-4723-b6a6-e8c2b10d614d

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
theorem _root_.solution (g : V ≃ₗ[E] V) {Λ : Submodule M.L.O V} (h : Submodule.span E (Λ : Set V) = ⊤) :
    Submodule.span E (img g Λ : Set V) = ⊤ := by
  have e : (img g Λ : Set V) = (g : V →ₗ[E] V) '' Λ := by
    unfold img; rw [Submodule.map_coe]; rfl
  rw [e, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top]
  exact g.surjective
end GlobalTheory.TermLat
