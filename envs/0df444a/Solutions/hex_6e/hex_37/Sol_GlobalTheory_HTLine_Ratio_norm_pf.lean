-- Prove2me | solution 1 for GlobalTheory.HTLine.Ratio.norm_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:25.218996+00:00
-- url     : https://prove2.me/submissions/a1e4b7a5-a6fe-4dcf-a72d-f3a8b2eedb12

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainFrameHasDRStatement
import Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuationStatement
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsionStatement
import Definitions.hex_e0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameResidueStatement
import Definitions.hex_21.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombinationStatement
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGalois
import Theorems.hex_3e.hex_61.Thm_GlobalTheory_HTLine_Ratio_pf_pair
import Theorems.hex_ff.hex_38.Thm_GlobalTheory_HTLine_Ratio_exists_norm_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_a7.hex_54.Thm_GlobalTheory_NormMod_exists_norm_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Ratio
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLine.Ratio
theorem _root_.solution {C : Type} [NormedField C] {m n : ℕ} (x : Fin m → C) (y : Fin n → C) : ‖pf x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_) ?_
  · rw [pf, norm_mul]
    exact mul_le_mul (norm_le_pi_norm x _) (norm_le_pi_norm y _) (norm_nonneg _) (norm_nonneg _)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : ‖x‖ = 0 := by rw [norm_eq_zero]; exact Subsingleton.elim _ _
      rw [this, zero_mul]; exact norm_nonneg _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : ‖y‖ = 0 := by rw [norm_eq_zero]; exact Subsingleton.elim _ _
      rw [this, mul_zero]; exact norm_nonneg _
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi⟩ := exists_norm_eq x
    obtain ⟨j, hj⟩ := exists_norm_eq y
    rw [hi, hj, ← norm_mul, ← pf_pair]
    exact norm_le_pi_norm _ _
end GlobalTheory.HTLine.Ratio
