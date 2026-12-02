-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.mean_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:08.342403+00:00
-- url     : https://prove2.me/submissions/8b2c471a-f16d-4a02-bcab-e04a7aeab9ab

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_d5.hex_57.Thm_Formalism_MainNotions_G_CountingStatementReduction_double_count
import Theorems.hex_5d.hex_b8.Thm_Formalism_MainNotions_G_CountingStatementReduction_keptSum_eq_classes
import Theorems.hex_f9.hex_e9.Thm_Formalism_MainNotions_G_CountingStatementReduction_rank_ge
import Theorems.hex_f1.hex_e9.Thm_Formalism_MainNotions_G_CountingStatementReduction_box_card
import Theorems.hex_f2.hex_e9.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanBox_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
variable (C0 CE1 CE2 X)
variable {C0 CE1 CE2 X}
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {D : Formalism.BasicNotions.D7} {CYb Cde Ck CD Cb Cc : ℝ} (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (h11 : adm11 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X)
    (hfin : ∀ aTop : Fin X.s → ℕ, {b | Kept X.p X.r (X.S C0 CE1 CE2) aTop b}.Finite)
    (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hC5 : DigitClassDimensionComparison C0 CE1 CE2 X g ε) (hFlat : RestFlat C0 CE1 CE2 X K) :
    meanBox X (fun aTop aPlus => (keptSum C0 CE1 CE2 X (g aTop aPlus) aTop : ℝ) /
      (keptSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X aTop aPlus) aTop : ℝ)) ≤ 2 * ε * K := by
  rw [meanBox_eq]
  have hmem : ∀ a ∈ box X, a.1 ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA) ∧ a.2 ∈ X.winA := by
    intro a ha
    unfold box at ha
    exact Finset.mem_product.1 ha
  have key := double_count (box X) (clSet C0 CE1 CE2 X) (fun dl a => Compat C0 CE1 CE2 X dl a.1)
    (fun dl a => (clSum C0 CE1 CE2 X (g a.1 a.2) a.1 dl : ℝ))
    (fun dl a => (clSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X a.1 a.2) a.1 dl : ℝ))
    (fun dl a => (mCl C0 CE1 CE2 X dl a.1 : ℝ)) ε K hε hK
    (fun _ _ _ _ => Nat.cast_nonneg _) (fun _ _ _ _ => Nat.cast_nonneg _)
    (fun dl _ a ha hc => rank_ge hH h11 a.1 a.2 (hmem a ha).1 (hmem a ha).2 dl hc)
    hC5 (fun a ha a' ha' => hFlat a.1 (hmem a ha).1 a'.1 (hmem a' ha').1)
  have hsum : ∑ a ∈ box X, (keptSum C0 CE1 CE2 X (g a.1 a.2) a.1 : ℝ) /
      (keptSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X a.1 a.2) a.1 : ℝ) ≤ 2 * ε * K * (box X).card := by
    refine le_trans (le_of_eq ?_) key
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [keptSum_eq_classes (hfin a.1), keptSum_eq_classes (hfin a.1), Nat.cast_sum, Nat.cast_sum]
  rw [box_card] at hsum
  exact div_le_of_le_mul₀ (by positivity) (by positivity) hsum
end Formalism.MainNotions.G.CountingStatementReduction
