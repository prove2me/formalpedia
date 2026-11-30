-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_mul_a00912b81fc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:12:42.258194+00:00
-- url     : https://prove2.me/submissions/887b23f5-bcaf-463a-af8b-7a294a2ec9f9

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (LatV D)) (N : LatV D → ℕ∞) (B P : ℝ)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hM : MeanLe D F0 what₂ N B) (n : LatV D → ℕ)
    (hn : ∀ Λ ∈ what₂, ((n Λ : ℕ) : ℝ≥0∞) ≤ (N Λ : ℝ≥0∞) * ENNReal.ofReal P) :
    ∑ Λ ∈ what₂, wRow D F0 Λ * n Λ ≤ massRows D F0 what₂ * (B * P) := by
  have hw : ∀ Λ, 0 ≤ wRow D F0 Λ := fun Λ => by unfold wRow; positivity
  have hmass : 0 ≤ massRows D F0 what₂ := Finset.sum_nonneg (fun Λ _ => hw Λ)
  unfold MeanLe at hM
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hmass (mul_nonneg hB hP))]
  calc ENNReal.ofReal (∑ Λ ∈ what₂, wRow D F0 Λ * (n Λ : ℝ))
      = ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * ((n Λ : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun Λ _ => mul_nonneg (hw Λ) (Nat.cast_nonneg _))]
        refine Finset.sum_congr rfl (fun Λ _ => ?_)
        rw [ENNReal.ofReal_mul (hw Λ), ENNReal.ofReal_natCast]
    _ ≤ ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * ((N Λ : ℝ≥0∞) * ENNReal.ofReal P) := by
        gcongr with Λ hΛ
        exact hn Λ hΛ
    _ = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N Λ : ℝ≥0∞)) * ENNReal.ofReal P := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun Λ _ => ?_)
        rw [mul_assoc]
    _ ≤ ((∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal B) * ENNReal.ofReal P :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = ENNReal.ofReal (massRows D F0 what₂ * (B * P)) := by
        show _ = ENNReal.ofReal ((∑ Λ ∈ what₂, wRow D F0 Λ) * (B * P))
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun Λ _ => hw Λ), ENNReal.ofReal_mul hB,
          ENNReal.ofReal_sum_of_nonneg (fun Λ _ => hw Λ), mul_assoc]
end Formalism.MainNotions.BridgeLemma₂
