-- Prove2me | solution 1 for CrystallineSemistableComparison.E.isFirstChern_of_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T20:40:23.1731+00:00
-- url     : https://prove2.me/submissions/63331c00-5ceb-45a9-94f9-7832c64d590b

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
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
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]
namespace CrystallineSemistableComparison.E
theorem _root_.solution {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l} {D : LineData X}
    {y : ∀ n, MH (PX q κ) n 2}
    (h : ∀ (C : Type 1) [Category.{0} C] (G : C ⥤ El (PX q κ)) (Λ : Lift G D) (n : ℕ),
      ∃ (z : Cn (G ⋙ modF (AcrEl (PX q κ) n)) 2), Λ.IsCoc n z ∧ ∃ hz : d (G ⋙ modF (AcrEl (PX q κ) n)) 2 z = 0,
        (cx (G ⋙ modF (AcrEl (PX q κ) n))).cls z hz = (Mor.restrict (modF (AcrEl (PX q κ) n)) G).pull 2 (y n)) :
    IsFirstChernClassOfLineBundle q κ D y := fun C _ G Λ n =>
  (h C G Λ n).elim fun z a => a.2.elim fun hz b => Exists.intro z (Exists.intro hz (And.intro a.1 b))
end CrystallineSemistableComparison.E
