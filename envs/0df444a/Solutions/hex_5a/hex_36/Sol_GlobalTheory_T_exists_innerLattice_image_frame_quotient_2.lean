-- Prove2me | solution 2 for GlobalTheory.T.exists_innerLattice_image_frame_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:55:38.932303+00:00
-- url     : https://prove2.me/submissions/34117559-288c-4271-b769-56c85ea02a58

import Mathlib
import Definitions.hex_2e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeImageFrameQuotient
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_1c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeImageFrameQuotientStatement
import Theorems.hex_5f.hex_7b.Thm_GlobalTheory_StdLatInner_exists_inner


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∀ y : Fin r → V, (∀ a, y a ∈ Λ) → (∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0) → ∃ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ Fr.IsInner L := by
  first | exact @GlobalTheory.StdLatInner.exists_inner | exact GlobalTheory.StdLatInner.exists_inner | (intros; apply GlobalTheory.StdLatInner.exists_inner <;> assumption)
end _root_.GlobalTheory.T
