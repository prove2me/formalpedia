-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:41.373853+00:00
-- url     : https://prove2.me/submissions/2ae65324-1f91-40b2-a38d-98880ba5a1f9

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_ed.hex_08.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_indep
import Theorems.hex_55.hex_8d.Thm_Formalism_MainNotions_LiftingTheory_phii_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (W : LocWach PD LL O v n) [IsHausdorff (Ideal.span {((PD.p : ℕ) : O)}) O]
    (a : Fin PD.p → LetA O n) (h : ∑ k : Fin PD.p, letπ ^ (k : ℕ) * W.φA (a k) = 0) :
    ∀ k, a k = 0 := by
  have hφ : W.φ₀ PowerSeries.X = (1 + PowerSeries.X) ^ PD.p - 1 := by rw [W.φ₀_X, W.q₀_def]
  intro k
  funext j
  have hj := congrFun h (j + 1)
  rw [Finset.sum_apply] at hj
  have e : ∀ k : Fin PD.p, ((letπ : LetA O n) ^ (k : ℕ) * W.φA (a k)) (j + 1) =
      PowerSeries.X ^ (k : ℕ) * W.φ₀ (a k j) := by
    intro k
    change PowerSeries.X ^ (k : ℕ) * W.φ₀ (a k (j + 1 - 1)) = _
    rw [add_sub_cancel_right]
  simp_rw [e] at hj
  exact phii_indep PD.p PD.hp W.φ₀ hφ (fun k => a k j) hj k
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
