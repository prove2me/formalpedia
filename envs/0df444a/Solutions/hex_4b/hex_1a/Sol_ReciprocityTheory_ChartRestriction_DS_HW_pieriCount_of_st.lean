-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.pieriCount_of_st
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:39:01.094909+00:00
-- url     : https://prove2.me/submissions/3f8cf7b6-6d26-454a-ac28-baeb197aea52

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_a5.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensRepB
import Definitions.hex_ca.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensHW
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_4a.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_CountNotTwoOfFinrankLeOne
import Theorems.hex_18.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_mem_kSpan_self
import Theorems.hex_54.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_mem_khwSub_iff
import Theorems.hex_b0.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_eq_zero_of_orth
import Theorems.hex_6e.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_not_two_of_finrank_le_one
import Theorems.hex_06.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_finrank_piLp
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_weylK_eq
import Theorems.hex_38.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_weylK_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a3.hex_f5.Thm_Formalism_REAL_kOrth
import Theorems.hex_90.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kHighest_w
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_67.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kSpan_eq_top
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (hc : CompRedStatement) (hr : KRepRelStatement) (ht : TensRepStatement)
    (hh : TensHWStatement) (hw : WeylPosStatement) : PieriCountStatement := by
  intro n ε Λ T ι _ _ ρ dρ γ hρc hdρ hrelM hdiag hinj hsum hvan
  obtain ⟨τ, D, hτc, hD, hunits⟩ := ht n ε Λ T ι ρ dρ hρc hdρ
  let R : KRep ε :=
    { V := PiLp 2 (fun _ : ι => T.V), τ := τ, cont := hτc, dτ := D, hasDeriv := hD }
  have hRu : R.units = tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1)) := by
    funext a b
    exact hunits a b
  obtain ⟨hrelR, hunitR⟩ := hr n ε R
  obtain ⟨m, x, μ, hx, horth, htop, hfin, -, hT⟩ := hc n ε R
  rw [hRu] at hrelR hunitR hx horth htop hfin
  have hTH := hh T.V n ε (kunits T) Λ T.w ι (fun a b => dρ (Matrix.single a b 1)) γ
    (KType.kRel T) (KType.kUnit T) (KType.kHighest_w T) (KType.kSpan_eq_top T) hrelM hdiag

  have hdimk : ∀ k, (Module.finrank ℂ (Formalism.REAL.kSpan ε
      (tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1))) (x k)) : ℝ) = weylK ε (μ k) := by
    intro k
    obtain ⟨Tk, -, hfr, -⟩ := hT k
    rw [hRu] at hfr
    rw [← hfr]
    exact count_weylK_eq Tk
  have hpos : ∀ k, 0 < weylK ε (μ k) := fun k => by
    obtain ⟨Tk, -⟩ := hT k
    exact count_weylK_pos Tk

  choose idx hidx using fun k => hTH.1 (μ k) (x k) (hx k).1 (hx k).2
  have hcard1 : ∀ i, Nat.card {j : ι // Λ + γ i = Λ + γ j} = 1 := by
    intro i
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨i, rfl⟩, fun j => Subtype.ext (hinj (add_left_cancel j.2)).symm⟩

  have hidx_inj : Function.Injective idx := by
    intro k k' hkk'
    by_contra hne
    obtain ⟨hfd, hle⟩ := hTH.2 (Λ + γ (idx k))
    rw [hcard1] at hle
    have hk : x k ∈ khwSub ε (tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1)))
        (Λ + γ (idx k)) := by
      rw [count_mem_khwSub_iff, ← hidx k]
      exact (hx k).2
    have hk' : x k' ∈ khwSub ε (tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1)))
        (Λ + γ (idx k)) := by
      rw [count_mem_khwSub_iff, hkk', ← hidx k']
      exact (hx k').2
    exact count_not_two_of_finrank_le_one _ hle hk hk' (hx k).1 (hx k').1
      (horth k k' hne _ (count_mem_kSpan_self _ _ _) _ (count_mem_kSpan_self _ _ _))

  have hpiece : ∀ (ν : Fin n → ℝ) (y : PiLp 2 (fun _ : ι => T.V)), y ≠ 0 →
      Formalism.REAL.KHighest ε (tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1))) ν y →
      ∃ k, μ k = ν := by
    intro ν y hy0 hy
    by_contra hno
    push Not at hno
    apply hy0
    refine count_eq_zero_of_orth _ htop y fun k z hz => ?_
    exact Formalism.REAL.kOrth _ n ε _ ν (μ k) y (x k) hrelR hunitR hy (hx k).2 (hno k).symm y
      (count_mem_kSpan_self _ _ _) z hz
  have hnn : ∀ i, 0 ≤ weylK ε (Λ + γ i) := by
    intro i
    by_cases hd : KDom ε (Λ + γ i)
    · exact (hw n ε _ hd).le
    · rw [hvan i hd]
  refine ⟨?_, ?_⟩
  · intro i0 hd0
    by_contra hno
    push Not at hno
    have hne : ∀ k, idx k ≠ i0 := fun k h =>
      hno (x k) (hx k).1 (by rw [← h, ← hidx k]; exact (hx k).2)
    have hdimR : (Module.finrank ℂ (PiLp 2 (fun _ : ι => T.V)) : ℝ) =
        (Fintype.card ι : ℝ) * weylK ε Λ := by
      rw [count_finrank_piLp, Nat.cast_mul, count_weylK_eq T]
    have hdimR' : (Module.finrank ℂ (PiLp 2 (fun _ : ι => T.V)) : ℝ) =
        ∑ k, weylK ε (Λ + γ (idx k)) := by
      have hfin' : Module.finrank ℂ (PiLp 2 (fun _ : ι => T.V)) = ∑ k, Module.finrank ℂ
          (Formalism.REAL.kSpan ε (tensAct (kunits T) (fun a b => dρ (Matrix.single a b 1))) (x k)) := hfin
      rw [hfin', Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdimk, hidx]
    have hsub : univ.image idx ⊆ univ.erase i0 := by
      intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨hne k, Finset.mem_univ _⟩
    have h1 : ∑ k, weylK ε (Λ + γ (idx k)) = ∑ i ∈ univ.image idx, weylK ε (Λ + γ i) :=
      by rw [Finset.sum_image fun a _ b _ h => hidx_inj h]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
    have h3 := Finset.sum_erase_add univ (fun i => weylK ε (Λ + γ i)) (Finset.mem_univ i0)
    have h4 := hw n ε _ hd0
    linarith
  · intro ν y hy0 hy
    obtain ⟨i, hi⟩ := hTH.1 ν y hy0 hy
    obtain ⟨k, hk⟩ := hpiece ν y hy0 hy
    refine ⟨i, hi, ?_⟩
    by_contra hnd
    have hp := hpos k
    rw [hk, hi, hvan i hnd] at hp
    exact lt_irrefl (0 : ℝ) hp
end ReciprocityTheory.ChartRestriction.DS.HW
