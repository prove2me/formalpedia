-- Prove2me | solution 1 for CrystallineSemistableComparison.E.tCo_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T20:42:03.847051+00:00
-- url     : https://prove2.me/submissions/886b7333-1ae0-45ec-be1d-0b93bd482769

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_05.hex_55.Thm_CrystallineSemistableComparison_E_pull_smul_cls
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
theorem _root_.solution (M : Model l K) (G : C ⥤ El M.P) (n : ℕ) (e : EtFam l K) (v : Hl l (sch.obj (gb M)) (2 : ℕ) 0)
    (z : Cn (G ⋙ modF (AcrEl M.P n)) 2) (hz : d (G ⋙ modF (AcrEl M.P n)) 2 z = 0)
    (h : (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 (e M n 2 (v.1 n)) = (cx (G ⋙ modF (AcrEl M.P n))).cls z hz) :
    ∃ hz' : d (G ⋙ modF (AcrEl M.P n)) 2 (tCo G n 2 z) = 0,
      (cx (G ⋙ modF (AcrEl M.P n))).cls (tCo G n 2 z) hz' = (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 (e.tMul M v n) :=
  pull_smul_cls G _ _ z hz h
end CrystallineSemistableComparison.E
