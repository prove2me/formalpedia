-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.oPlus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:57:11.982153+00:00
-- url     : https://prove2.me/submissions/ec94190e-6f72-4f8e-a557-11cf13b00f39

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_2f.hex_73.Thm_Formalism_MainNotions_G_CountingStatementReduction_cap_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hK : Kept p r S aTop b) (hp : 1 ≤ p) (hE0 : 0 ≤ S.E0) (hLa0 : 0 ≤ S.La)
    (hLa : S.La / ((r : ℝ) + 1) + 4 / (p : ℝ) ^ 2 ≤ 1) (B : ℝ) (hB : ∀ i, (S.bTop i : ℝ) ≤ B)
    (hBp : (S.bPlus : ℝ) ≤ B) : (b.oPlus : ℝ) ≤ S.a + s * B + 2 * S.a * s + B := by
  have h := hK.2.2.2
  unfold Oplus at h
  have ha : (0 : ℝ) ≤ S.a := Nat.cast_nonneg _
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 := by positivity
  have hc0 : 0 ≤ S.La / ((r : ℝ) + 1) := div_nonneg hLa0 hr.le
  have hsum0 : (0 : ℝ) ≤ ∑ i, 2 * (S.a : ℝ) / (S.P p i : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hsum : (∑ i, 2 * (S.a : ℝ) / (S.P p i : ℝ)) ≤ 2 * S.a * s := by
    have : (∑ i : Fin s, 2 * (S.a : ℝ) / (S.P p i : ℝ)) ≤ ∑ _i : Fin s, 2 * (S.a : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hP : (1 : ℝ) ≤ (S.P p i : ℝ) := by
        unfold SegData.P
        exact_mod_cast Nat.one_le_pow _ _ hp
      exact div_le_self (by positivity) hP
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h5 : (S.La / ((r : ℝ) + 1) + 4 / (p : ℝ) ^ 2) * ∑ i, 2 * (S.a : ℝ) / (S.P p i : ℝ) ≤ 2 * S.a * s :=
    (mul_le_of_le_one_left hsum0 hLa).trans hsum
  have hb0 : (0 : ℝ) ≤ S.bPlus := Nat.cast_nonneg _
  have h6 : S.La * (S.bPlus : ℝ) / ((r : ℝ) + 1) ≤ B := by
    have : S.La * (S.bPlus : ℝ) / ((r : ℝ) + 1) = S.La / ((r : ℝ) + 1) * S.bPlus := by ring
    rw [this]
    exact (mul_le_of_le_one_left hb0 (by linarith)).trans hBp
  have h7 := cap_le (p := p) S b hp hE0 B hB s
  linarith
end Formalism.MainNotions.G.CountingStatementReduction
