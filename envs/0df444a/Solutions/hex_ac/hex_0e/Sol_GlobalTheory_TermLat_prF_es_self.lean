-- Prove2me | solution 1 for GlobalTheory.TermLat.prF_es_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:49.542085+00:00
-- url     : https://prove2.me/submissions/9a2294f1-e0f1-4313-a7cc-2ad248885297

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
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem solution (a : Fin r) : Fr.prF (Fr.es a) = 0 := by
  have iso (u v : Fin r) : H.h (Fr.es u) (Fr.es v) = 0 := Fr.h_ss _ _
  have pairing (u v : Fin r) : H.h (Fr.e u) (Fr.es v) = if u = v then 1 else 0 := Fr.h_es u v
  have dual (u v : Fin r) : H.h (Fr.es u) (Fr.e v) = if v = u then 1 else 0 := by
    rw [H.h_herm, pairing]; split_ifs <;> simp
  simp [FrameD.prF, iso, dual, ite_smul, Finset.sum_ite_eq']
