-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.val_le_one_of_Lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:24.404795+00:00
-- url     : https://prove2.me/submissions/68f4425a-56ab-491f-80a1-626a1d49783b

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjr : j ≤ r) {c : kˣ} (hc : valuation k (c : k) < 1)
    {x : Matrix (Fin n) (Fin r) k} (hL : Lc hjr c x) (i : Fin n) (a : Fin j) :
    valuation k (x i (Fin.castLE hjr a)) ≤ 1 := by
  have h1 : valuation k (idem k r n j i (Fin.castLE hjr a)) ≤ 1 := by
    simp only [idem, Matrix.of_apply]; split_ifs <;> simp
  have : x i (Fin.castLE hjr a) = (x i (Fin.castLE hjr a) - idem k r n j i (Fin.castLE hjr a)) +
      idem k r n j i (Fin.castLE hjr a) := by ring
  rw [this]
  exact (valuation k).map_add_le ((hL i a).trans hc.le) h1
end PositivityTheory.Rg.Ming.CoreX
