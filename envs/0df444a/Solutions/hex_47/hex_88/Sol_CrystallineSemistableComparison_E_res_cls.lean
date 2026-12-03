-- Prove2me | solution 1 for CrystallineSemistableComparison.E.res_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T20:40:28.087565+00:00
-- url     : https://prove2.me/submissions/19f550f6-5f25-42ce-9a34-2cd941da59f9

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
theorem _root_.solution (h6 : FRes) (E : EtIn) (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (G : C ⥤ El M.P) (n : ℕ)
    (x : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 1) (v : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 0)
    (hv : eM hN H r M n 0 2 v = eM hN H r M n 1 2 x) (y : CH.H (G ⋙ modF (AcrEl M.P n)) 2) (he : eG hN H r M G n 1 2 x = y) :
    (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 (eM hN H r M n 0 2 v) = y :=
  (congrArg (fun a => (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 a) hv).trans ((h6 E hN l H r K M C G n 1 2 x).trans he)
end CrystallineSemistableComparison.E
