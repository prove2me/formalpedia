-- Prove2me | solution 1 for GlobalTheory.DelParam.card_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:31.84946+00:00
-- url     : https://prove2.me/submissions/c6629ae0-b638-444a-b58b-97d6e68f6085

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (H : LocHW l P) {K LL : FinExt l} (h : Good K 1 LL) (hl : l ≠ 2)
include hl
namespace GlobalTheory.DelParam
theorem _root_.solution : (H.W K 1 LL h).DelF.card ≠ 0 := fun h0 => by
  have hc := card_torsion_mul_finrank P K LL (H.W K 1 LL h) hl h.2.2.1
  have h2l := (Fact.out : l.Prime).two_le
  rw [h0] at hc; omega
end GlobalTheory.DelParam
