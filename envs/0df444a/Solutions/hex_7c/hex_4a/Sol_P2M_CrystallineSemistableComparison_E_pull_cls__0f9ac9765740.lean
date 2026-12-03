-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T20:42:25.97001+00:00
-- url     : https://prove2.me/submissions/d40895a3-4f0a-494d-b468-c0798b211780

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_94.hex_a2.Thm_CrystallineSemistableComparison_E_pull_cls
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
namespace CrystallineSemistableComparison.E
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C D T P : Type 1} [Category.{0} C] [Category.{0} D]
    [Category.{0} T] [Category.{0} P] (G : C ⥤ D) (π : D ⥤ T) (ι : T ⥤ P) (A : P ⥤ CommAlgCat.{0} R')
    {L : C ⥤ ModuleCat.{0} R} (m : Mor L (modF (((G ⋙ π) ⋙ ι) ⋙ A)) σ) (z : Cn L 2) (hz : d L 2 z = 0) (a : CH.H L 2)
    (ha : a = (cx L).cls z hz) :
    ∃ hz' : d (G ⋙ modF ((π ⋙ ι) ⋙ A)) 2 (m.pullC 2 z) = 0,
      @Eq (CH.H (G ⋙ modF ((π ⋙ ι) ⋙ A)) 2) (m.pull 2 a) ((cx (G ⋙ modF ((π ⋙ ι) ⋙ A))).cls (m.pullC 2 z) hz') := by
  subst ha
  exact pull_cls m z hz
end CrystallineSemistableComparison.E
