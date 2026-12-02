-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.AH_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:35:52.22801+00:00
-- url     : https://prove2.me/submissions/e242a7be-479d-4069-9628-e1ce9fe61e41

import Definitions.hex_7f.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDC
import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_12.hex_a8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_T0_Data_usage__71522ee99d6c
import Theorems.hex_31.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_aNla_smul
import Theorems.hex_d3.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_aNla_supp
import Theorems.hex_1a.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_la_fin
import Theorems.hex_80.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_meanK_sub
import Theorems.hex_7f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_meanK_sum
import Theorems.hex_04.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_nLa_supp
import Theorems.hex_f6.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_nPa_support
import Theorems.hex_f8.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_nsg_smul
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory IsDedekindDomain
  ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (O : ∀ c, AddValuation (Ω c) (WithTop ℤ) → A c → ℤ)
    (Nr : ∀ c, A c → (Ω c →+* ℂ) → ℝ) (ta : ∀ c, A c) (a : ∀ c, Ω c) (ha : ∀ c, a c ≠ 0)
    (hOs : ∀ c v, d.admitted c v →
      ((O c v (a c • ta c) : ℤ) : WithTop ℤ) = v (a c) + (O c v (ta c) : WithTop ℤ))
    (hOf : ∀ c, {v | d.admitted c v ∧ O c v (ta c) ≠ 0}.Finite)
    (hOf' : ∀ c, {v | d.admitted c v ∧ O c v (a c • ta c) ≠ 0}.Finite)
    (hPf : ∀ c, {p | p ∈ d.HtOne ∧ d.anP h O c (ta c) p ≠ 0}.Finite)
    (hNs : ∀ c P, Nr c (a c • ta c) P = ‖P (a c)‖ * Nr c (ta c) P)
    (hN0 : ∀ c P, Nr c (ta c) P ≠ 0)
    (hI : ∀ c sg, Integrable (d.aI Nr c (ta c) sg) (blockSphereProb d.D (d.N + 1)))
    (hI' : ∀ c sg, Integrable (d.aI Nr c (a c • ta c) sg) (blockSphereProb d.D (d.N + 1))) :
    d.AH h O Nr (fun c => a c • ta c) = d.AH h O Nr ta := by
  set U := ⋃ c, ({la : HeightOneSpectrum (𝓞 K) | ∃ w ∈ d.PlOver la c, O c (d.Wres c w) (ta c) ≠ 0} ∪
    {la : HeightOneSpectrum (𝓞 K) | ∃ w ∈ d.PlOver la c, O c (d.Wres c w) (a c • ta c) ≠ 0}) with hUdef
  have hU : U.Finite := Set.finite_iUnion fun c =>
    (d.la_fin hd h c (fun v => O c v (ta c)) (hOf c)).union (d.la_fin hd h c (fun v => O c v (a c • ta c)) (hOf' c))
  have e1 : ∑ᶠ la, d.aNla h O ta la * logNorm la = ∑ la ∈ hU.toFinset, d.aNla h O ta la * logNorm la := by
    apply finsum_eq_sum_of_support_subset
    intro la hla
    rw [Set.Finite.coe_toFinset]
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (d.aNla_supp hd h O ta (Function.support_mul_subset_left _ _ hla))
    exact Set.mem_iUnion.2 ⟨c, Or.inl hc⟩
  have e2 : ∑ᶠ la, d.aNla h O (fun c => a c • ta c) la * logNorm la =
      ∑ la ∈ hU.toFinset, d.aNla h O (fun c => a c • ta c) la * logNorm la := by
    apply finsum_eq_sum_of_support_subset
    intro la hla
    rw [Set.Finite.coe_toFinset]
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1
      (d.aNla_supp hd h O (fun c => a c • ta c) (Function.support_mul_subset_left _ _ hla))
    exact Set.mem_iUnion.2 ⟨c, Or.inr hc⟩
  have e3 : ∀ c, ∑ᶠ la, (d.nLa h c la (algebraMap (Ω c) (OmS (Ω c) d.D d.N) (a c)) : ℝ) * logNorm la =
      ∑ la ∈ hU.toFinset, (d.nLa h c la (algebraMap (Ω c) (OmS (Ω c) d.D d.N) (a c)) : ℝ) * logNorm la := by
    intro c
    apply finsum_eq_sum_of_support_subset
    intro la hla
    rw [Set.Finite.coe_toFinset]
    have hla' : la ∈ Function.support
        (fun la => d.nLa h c la (algebraMap (Ω c) (OmS (Ω c) d.D d.N) (a c))) := by
      intro h0; apply hla; simp only at h0 ⊢; rw [h0]; simp
    exact Set.mem_iUnion.2 ⟨c, d.nLa_supp hd h O c (ta c) (a c) (ha c) (hOs c) hla'⟩
  have hla : ∑ᶠ la, d.aNla h O (fun c => a c • ta c) la * logNorm la =
      ∑ᶠ la, d.aNla h O ta la * logNorm la +
        ∑ c, ∑ᶠ la, (d.nLa h c la (algebraMap (Ω c) (OmS (Ω c) d.D d.N) (a c)) : ℝ) * logNorm la := by
    rw [e1, e2, Finset.sum_congr rfl fun c _ => e3 c, Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro la _
    rw [d.aNla_smul hd h O ta a ha hOs la, add_mul, Finset.sum_mul]
  have hP : ∀ c, ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne),
      (d.anP h O c (a c • ta c) p : ℝ) * h0 (d.gen p) =
      ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), (d.anP h O c (ta c) p : ℝ) * h0 (d.gen p) +
      ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), (d.nPa h c p (a c) : ℝ) * h0 (d.gen p) := by
    intro c
    rw [finsum_mem_congr rfl (fun p hp => by
      rw [d.usage₆ hd h O c (ta c) (a c) (ha c) (hOs c) hp, Int.cast_add, add_mul])]
    apply finsum_mem_add_distrib'
    · refine (hPf c).subset ?_
      rintro p ⟨hp, hp0⟩
      exact ⟨hp, fun h0' => hp0 (by simp only; rw [h0']; simp)⟩
    · refine (d.nPa_support hd h c (a c) (ha c)).subset ?_
      rintro p ⟨hp, hp0⟩
      exact ⟨hp, fun h0' => hp0 (by simp only; rw [h0']; simp)⟩
  have hS : (fun sg => ∑ c, ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)),
      -Real.log (Nr c (a c • ta c) P)) ∂(blockSphereProb d.D (d.N + 1))) =
      fun sg => (∑ c, ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)),
        -Real.log (Nr c (ta c) P)) ∂(blockSphereProb d.D (d.N + 1))) -
        ∑ c, ∫ z, d.lsum c sg (a c) z ∂(blockSphereProb d.D (d.N + 1)) := by
    funext sg
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ =>
      d.nsg_smul hd h Nr c (ta c) (a c) (ha c) (hNs c) (hN0 c) sg (hI c sg) (hI' c sg)
  have hpf := fun c => d.pf hd h c (a c) (ha c)
  unfold AH
  rw [hla, hS, meanK_sub, Finset.sum_congr rfl fun c _ => hP c, Finset.sum_add_distrib]
  simp only [meanK_sum]
  rw [← Finset.sum_congr rfl fun c _ => hpf c, Finset.sum_add_distrib, add_div, Finset.sum_div]
  ring
end ReciprocityTheory.ChartRestriction.G.T0.Data
