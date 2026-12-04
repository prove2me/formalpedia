-- Prove2me | solution 1 for GlobalTheory.LocOver.orbit_reps_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:43:09.705198+00:00
-- url     : https://prove2.me/submissions/b34d9f52-b68c-45f0-bfd7-1bc8cd2f76e0

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Theorems.hex_f9.hex_bd.Thm_GlobalTheory_NonGenericLocalCheck_rel_equiv
import Theorems.hex_91.hex_fd.Thm_GlobalTheory_NonGenericLocalCheck_reps_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.LocOver
namespace GlobalTheory.LocOver
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V]
    [Module E V] (H : HermSp M V) (r : ℕ), ∀ P : FPair H r, Equivalence (Datum.Rel (P := P)) ∧ Nonempty (Reps P) ∧
    ∀ (d d' : Datum P) (t : Term V M r), Datum.Rel d d' → Over P d t → Over P d' t := by
  intro F _ _ _ E _ _ _ _ M _ V _ _ H r P
  have he := GlobalTheory.NonGenericLocalCheck.rel_equiv P
  refine ⟨he, GlobalTheory.NonGenericLocalCheck.reps_nonempty P, ?_⟩
  rintro d d' t hdd' ⟨g, hg, d'', h1, h2⟩
  exact ⟨g, hg, d'', he.trans (he.symm hdd') h1, h2⟩
end GlobalTheory.LocOver
