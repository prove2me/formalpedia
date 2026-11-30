-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.Mr_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:16.052726+00:00
-- url     : https://prove2.me/submissions/7403052b-2973-4eb9-b062-bb81e2ea2f33

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc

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
theorem _root_.solution (j : ℕ) (w c : k) (L : 𝓀[k] → 𝒪[k]) (ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) :
    (Mr j w c L ρ).det = w ^ Fintype.card {l : Fin r // j ≤ l.val} := by
  have hup : (Mr j w c L ρ).BlockTriangular id := by
    intro l l' hll
    have hne : l ≠ l' := fun h => lt_irrefl _ (h ▸ hll)
    have hv : l'.val < l.val := hll
    simp only [Mr, Matrix.of_apply, if_neg hne, add_zero]
    split_ifs with h1 h2
    · rfl
    · omega
    · simp
  rw [Matrix.det_of_upperTriangular hup]
  have hd : ∀ l : Fin r, Mr j w c L ρ l l = if l.val < j then 1 else w := by
    intro l
    simp only [Mr, Matrix.of_apply, if_true]
    split_ifs with h1 <;> simp_all
  simp only [hd]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Fintype.card_subtype]
  congr 2
  ext l
  simp [not_lt]
end PositivityTheory.Rg.Ming.CoreX
