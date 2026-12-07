-- Prove2me | solution 2 for GlobalTheory.TermLat.term_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:37.985345+00:00
-- url     : https://prove2.me/submissions/73f93b68-da3c-4ec5-9eef-4e0caf55772b

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_TermLat_img_fg
import Theorems.hex_7c.hex_ee.Thm_GlobalTheory_TermLat_img_span
import Theorems.hex_36.hex_aa.Thm_GlobalTheory_TermLat_LamStd_fg
import Theorems.hex_3c.hex_93.Thm_GlobalTheory_TermLat_LamStd_span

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
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
namespace GlobalTheory.TermLat
theorem _root_.solution {P : FPair H r} {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    t.abelian₂.FG ∧ Submodule.span E (t.abelian₂ : Set V) = ⊤ := by
  obtain ⟨-, -, ⟨n, -, -, hn⟩, -⟩ := ht
  rw [hn]
  exact ⟨img_fg n (LamStd_fg P.A d.hL), img_span n (LamStd_span P.A d.hL)⟩
end GlobalTheory.TermLat
