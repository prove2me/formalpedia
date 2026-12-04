-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipOnto.Fj_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:01:40.017428+00:00
-- url     : https://prove2.me/submissions/5ba98e03-d072-4640-b549-e8058790c2f7

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto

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
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {H} {r : ℕ} (Fr : FrameD H r)
namespace GlobalTheory.LocOver.UnipOnto
theorem _root_.solution (j : ℕ) (b : Fin r) (hb : j ≤ b.val) : ∀ w ∈ Fr.Fj j, H.h w (Fr.es b) = 0 := by
  have : Fr.Fj j ≤ LinearMap.ker (lf H (Fr.es b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hab : a ≠ b := by
      intro h; subst h; exact absurd (show a.val < j from ha) (by omega)
    show H.h (Fr.f a.castSucc) (Fr.es b) = 0
    rw [Fr.h_es, if_neg hab]
  exact fun w hw => this hw
end GlobalTheory.LocOver.UnipOnto
