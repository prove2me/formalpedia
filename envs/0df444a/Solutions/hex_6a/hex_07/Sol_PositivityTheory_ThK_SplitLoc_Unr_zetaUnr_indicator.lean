-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.Unr.zetaUnr_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T14:28:58.544518+00:00
-- url     : https://prove2.me/submissions/7512db06-22b2-4928-94fe-22ae59b9c5eb

import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_d7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeOfCompleteHomogeneousLe
import Definitions.hex_22.hex_0b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_UpperProjectionInverseTransposeRightInverse
import Theorems.hex_0d.hex_e1.Thm_PositivityTheory_ThK_SplitLoc_Unr_gen_geom
import Theorems.hex_48.hex_db.Thm_PositivityTheory_ThK_SplitLoc_Unr_conv_natCast
import Theorems.hex_09.hex_9f.Thm_PositivityTheory_ThK_SplitLoc_Unr_conv_neg
import Theorems.hex_67.hex_47.Thm_PositivityTheory_ThK_SplitLoc_Unr_zCoeff_eq
import Theorems.hex_f1.hex_5b.Thm_PositivityTheory_ThK_SplitLoc_Unr_Jm_hnf
import Theorems.hex_ed.hex_98.Thm_PositivityTheory_ThK_SplitLoc_Unr_Jm_indicator
import Theorems.hex_e0.hex_de.Thm_PositivityTheory_ThK_SplitLoc_Unr_natDegree_invL_le
import Theorems.hex_7a.hex_85.Thm_PositivityTheory_ThK_SplitLoc_Unr_coe_invL
import Theorems.hex_1a.hex_65.Thm_PositivityTheory_ThK_SplitLoc_Unr_sb_indicator_sq
import Theorems.hex_51.hex_17.Thm_PositivityTheory_ThK_SplitLoc_Unr_zetaUnr_eq_conv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.ThK.SplitLoc.Unr
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) {ν : kˣ →* ℂˣ} (hν : IsUnram ν) (n d : ℕ) :
    zetaUnr n d ϖ ν (Set.indicator {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]} 1) = 1 := by
  have hφ := sb_indicator_sq (k := k) n
  obtain ⟨_, -, h0, -⟩ := Jm_hnf hϖ hφ (fun x hx => by
      by_contra hc
      exact hx (Set.indicator_of_notMem (s := {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]}) hc _)) 0
    (fun x y hy => by
      have hy' : ∀ i j, y i j ∈ 𝒪[k] := fun i j => by simpa [Valuation.mem_integer_iff] using hy i j
      by_cases hx : x ∈ {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]}
      · have hxy : x + y ∈ {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]} :=
          fun i j => add_mem (hx i j) (hy' i j)
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxy]
        rfl
      · have hxy : x + y ∉ {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]} := fun h =>
          hx fun i j => by simpa using sub_mem (h i j) (hy' i j)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxy])
  have hf : ∀ m < 0, zCoeff n d ϖ ν (Set.indicator {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]} 1) m = 0 :=
    fun m hm => by rw [zCoeff_eq hϖ hν d hφ, h0 m hm, mul_zero]
  have key : (invL n d ϖ ν : PowerSeries ℂ) * PowerSeries.mk (fun s : ℕ =>
      zCoeff n d ϖ ν (Set.indicator {X : Matrix (Fin n) (Fin n) k | ∀ i j, X i j ∈ 𝒪[k]} 1) s) = 1 := by
    rw [coe_invL]
    convert gen_geom (fun i : Fin n => cst d ϖ ν * (resCard k : ℂ) ^ (n - 1 - (i : ℕ))) using 3
    funext t
    rw [zCoeff_eq hϖ hν d hφ, Jm_indicator, zpow_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [(Finset.mem_piAntidiag.1 ha).1]
  rw [zetaUnr_eq_conv, finsum_eq_single _ ((0 : ℕ) : ℤ), conv_natCast (natDegree_invL_le n d ϖ ν) hf, key]
  · simp
  · intro m hm
    rcases lt_or_ge m 0 with h | h
    · exact conv_neg hf h
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [conv_natCast (natDegree_invL_le n d ϖ ν) hf, key, PowerSeries.coeff_one, if_neg]
      exact fun ht => hm (by rw [ht])
end PositivityTheory.ThK.SplitLoc.Unr
