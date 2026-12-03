-- Prove2me | solution 1 for CrystallineSemistableComparison.E.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T20:46:57.718216+00:00
-- url     : https://prove2.me/submissions/77af1e7c-358b-4cc6-b4c7-96efc32300d5

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_1f.hex_9e.Thm_CrystallineSemistableComparison_E_eG_cls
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
theorem _root_.solution (h4 : EtaleFirstChernKummer) (h5 : FKum) (h6 : FRes) (E : EtIn) (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K)
    (D : LineData M.X) (D' : LineData (gb M)) (π : D'.Y ⟶ D.Y)
    (hD : D.IsBC (pullback.fst _ _ ≫ pullback.fst _ _ : gb M ⟶ M.X) D' π) (L : cech D'.f ⟶ ofCat (glCat 1)) (hL : D'.IsMap L) (n : ℕ)
    (hI : GlobalTheory.EtC.Inv (l ^ n) (cech D'.f)) (x : Ht (l ^ n) (sch.obj (gb M)) 2 1) (hx : pull _ (cechAug D'.f) _ 2 x = c1 (l ^ n) L)
    (G : C ⥤ El M.P) (Λ : Lift G D) :
    ∃ z : Cn (G ⋙ modF (AcrEl M.P n)) 2, Λ.IsCoc n (tCo G n 2 z) ∧ ∃ hz : d (G ⋙ modF (AcrEl M.P n)) 2 z = 0,
      eG hN H r M G n 1 2 x = (cx (G ⋙ modF (AcrEl M.P n))).cls z hz := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact (h5 hN l H r K M D D' π hD C G Λ n).elim fun z a => a.1.elim fun k =>
    (h4 E.gen E.kum E.c1 (l ^ n) C _ (gb M) (pts H r M G n) D' L hL hI x hx z k).elim fun hz he =>
      Exists.intro (lcCo hN H r G n 2 z) (And.intro a.2 (eG_cls hN H r M G n x z hz he))
end CrystallineSemistableComparison.E
