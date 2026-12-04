-- Prove2me | solution 1 for GlobalTheory.DelParam.trace_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:34.025998+00:00
-- url     : https://prove2.me/submissions/2af08a64-cca5-4af3-810e-a3ecd990c346

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueSum
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Theorems.hex_30.hex_61.Thm_GlobalTheory_DelParam_eisAt_one
import Theorems.hex_c4.hex_be.Thm_GlobalTheory_DelParam_card_eq
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_DelParam_exists_eisenstein
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_exists_cyclotomicChar_padicInt_units
import Theorems.hex_16.hex_4c.Thm_P2M_GlobalTheory_WachTie_____spec_763719c8e141


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr GlobalTheory.WachTie
open GlobalTheory GlobalTheory.DelParam
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) {K LL : FinExt l}
  (h : Good K 1 LL) (hl : l ≠ 2)
include hl
set_option maxHeartbeats 800000
namespace GlobalTheory.DelParam
theorem _root_.solution (h1 : Module.finrank ↥(K0 K) ↥K.1 = 1) :
    (H.W K 1 LL h).DelF.card = l - 1 ∧
    Associated (H.W K 1 LL h).π₀₁ (X ^ (H.W K 1 LL h).DelF.card) ∧
    (∀ δ ∈ (H.W K 1 LL h).DelF, (H.W K 1 LL h).γ₀ δ (H.W K 1 LL h).π₀₁ = (H.W K 1 LL h).π₀₁) ∧
    EisAt (H.W K 1 LL h) l 1 (H.W K 1 LL h).π₀₁
      (Polynomial.X + Polynomial.C ((l : ℕ) : ↥(OL LL))) := by
  have hc := card_eq H h hl
  rw [h1, Nat.div_one] at hc
  obtain ⟨χ, hχ, -⟩ := GlobalTheory.exists_cyclotomicChar_padicInt_units P K LL (H.W K 1 LL h)
  obtain ⟨p2, p3, p4⟩ := π₀₁_spec (H.W K 1 LL h) (P.PD_p K) χ hχ hl hc
  obtain ⟨_, _, hu⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  exact ⟨hc, p2, p3, eisAt_one (H.W K 1 LL h) hu _ p4 _ h1 (exists_eisenstein H h hl _ p2 p3)⟩
end GlobalTheory.DelParam
