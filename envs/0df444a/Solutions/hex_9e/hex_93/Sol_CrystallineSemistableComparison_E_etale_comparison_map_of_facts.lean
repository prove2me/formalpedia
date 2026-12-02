-- Prove2me | solution 1 for CrystallineSemistableComparison.E.etale_comparison_map_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:44:11.132332+00:00
-- url     : https://prove2.me/submissions/dd3e772e-7f8b-4131-8b7c-e3384b04d544

import Mathlib
import Definitions.hex_ea.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_MapUgCToUg
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.E
theorem _root_.solution (h0 : RootsEx) (hN : LcNat) (h1 : FRed) (h2 : FEqui) (h3 : FPhi) (h4 : FNat) (h5 : FCup) (h6 : FRoot)
    (h7 : FirstChernClassFamily) : EtaleComparisonMapExists := by
  intro hE l _ H K
  obtain ⟨r⟩ := h0 l
  show ∃ e : EtFam l K, e.Good
  exact ⟨eFam hN H r K, ⟨h1 hE hN l H r K, h2 hE hN l H r K, h3 hN l H r K, h4 hE hN l H r K,
    fun M n i j x y => h5 hE hN l H r K M n 0 0 0 rfl i j (i + j) rfl x y,
    fun M => h6 hE hN l H r K M 0, h7 hE hN l H r K⟩⟩
end CrystallineSemistableComparison.E
