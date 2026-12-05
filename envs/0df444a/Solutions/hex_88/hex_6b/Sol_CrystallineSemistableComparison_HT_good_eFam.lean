-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.good_eFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:20.302148+00:00
-- url     : https://prove2.me/submissions/af60fc05-5f30-46b0-bdcd-cf3a27c8fe10

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_62.hex_e9.Thm_CrystallineSemistableComparison_E_Main_fCup
import Theorems.hex_66.hex_20.Thm_CrystallineSemistableComparison_E_Main_fEqui
import Theorems.hex_31.hex_af.Thm_CrystallineSemistableComparison_E_Main_fNat
import Theorems.hex_af.hex_49.Thm_CrystallineSemistableComparison_E_Main_fPhi
import Theorems.hex_1d.hex_21.Thm_CrystallineSemistableComparison_E_Main_fRed
import Theorems.hex_73.hex_f8.Thm_CrystallineSemistableComparison_E_Main_fRoot
import Theorems.hex_52.hex_77.Thm_CrystallineSemistableComparison_E_Main_firstChern_family
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_E_Main_lcNat
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_d4.hex_c3.Thm_GlobalTheory_CompanionTheory_EtCupF_fCup
import Theorems.hex_5d.hex_cc.Thm_GlobalTheory_CompanionTheory_FEquiProof_fEqui
import Theorems.hex_b9.hex_0f.Thm_GlobalTheory_CompanionTheory_FNatProof_fNat
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_CompanionTheory_FrobLc_fPhi
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_CompanionTheory_LcNatProof_lcNat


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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (H : RIn l) (r : Roots l) (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : (eFam lcNat H r K).Good :=
  ⟨fRed etIn lcNat l H r K, fEqui etIn lcNat l H r K, fPhi lcNat l H r K, fNat etIn lcNat l H r K,
    fun M n i j x y => fCup etIn lcNat l H r K M n 0 0 0 (add_zero 0) i j (i + j) rfl x y,
    fun M => fRoot etIn lcNat l H r K M 0, firstChern_family etIn lcNat l H r K⟩
end CrystallineSemistableComparison.HT
