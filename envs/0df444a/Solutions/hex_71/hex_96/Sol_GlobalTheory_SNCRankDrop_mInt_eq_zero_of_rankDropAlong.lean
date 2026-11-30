-- Prove2me | solution 1 for GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:42.573811+00:00
-- url     : https://prove2.me/submissions/1ab9326c-d7c7-4ae9-850c-bdd949271491

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_SNCRankDrop_holoMap_comp
import Theorems.hex_61.hex_aa.Thm_GlobalTheory_SNCRankDrop_analyticAt_compat
import Theorems.hex_89.hex_a7.Thm_GlobalTheory_SNCRankDrop_insZero_apply
import Theorems.hex_4d.hex_ce.Thm_GlobalTheory_SNCRankDrop_finrank_range_comp_le
import Theorems.hex_0a.hex_79.Thm_ReciprocityTheory_AnForm_M_holoMap_preimage_mem_nhds
import Theorems.hex_3a.hex_d4.Thm_ReciprocityTheory_AnForm_M_rankDrop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCRankDrop
open Filter Topology
namespace GlobalTheory.SNCRankDrop
theorem _root_.solution : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas (n + 1) Y) (μ : Y → X) (hμ : HoloMap B A μ) (q r : ℕ) (L : Fin q → LocPot X)
    (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ) (k : Fin r)
    (C : FinHolAtlas n (W k)), HoloMap C B Subtype.val → GlobalTheory.SNCComp.IsSNCAtlas B μ L t W e k C →
    RankDropAlong A μ B (W k) → ∀ Φ : Fin n → LocPot X, (∀ i, IsPotential A (Φ i)) →
    ∀ g : W k → ℝ, mInt C (fun i => ((Φ i).pullback μ hμ.1).pullback Subtype.val continuous_subtype_val) g = 0 := by
  intro d n X Y _ _ A B μ hμ q r L t W e k C hC hS hR Φ hΦ g
  refine rankDrop A C (μ ∘ Subtype.val) (holoMap_comp hμ hC) ?_ Φ hΦ g
  intro j k' z hz hk'
  obtain ⟨y, χ, κ, a, hχ, -, hκ, -, hW, -, hsrc, -, htgt, hsymm⟩ := hS j
  have hzt : insZero a z ∈ χ.target := by
    have := hz
    rw [htgt] at this
    exact this
  set w : Y := ((C.chart j).symm z).1 with hw
  have hwχ : w = χ.symm (insZero a z) := hsymm z hz
  have hws : w ∈ χ.source := hwχ ▸ χ.map_target hzt
  have hχw : χ w = insZero a z := by rw [hwχ, χ.right_inv hzt]
  have hWk : W k ∩ χ.source = {w' | w' ∈ χ.source ∧ χ w' a = 0} := by
    rw [hW k]
    ext v
    simp [hκ]
  have hlt := hR w ((C.chart j).symm z).2 χ a hχ hws hWk
  rw [hχw] at hlt
  set k₀ := chartIdx A (μ w) with hk₀
  have hk₀s : μ w ∈ (A.chart k₀).source := Classical.choose_spec (A.cover (μ w))
  have hk's : μ w ∈ (A.chart k').source := hk'
  set F : (Fin (n + 1) → ℂ) → (Fin d → ℂ) := fun z => A.chart k₀ (μ (χ.symm z)) with hF
  have hFa : AnalyticAt ℂ F (insZero a z) := analyticAt_compat hμ hχ k₀ hzt (hwχ ▸ hk₀s)
  have hFz : F (insZero a z) = A.chart k₀ (μ w) := by rw [hwχ]
  have hTa : AnalyticAt ℂ (A.chart k' ∘ (A.chart k₀).symm) (F (insZero a z)) := by
    rw [hFz]
    refine A.holo k₀ k' _ ⟨(A.chart k₀).map_source hk₀s, ?_⟩
    simp only [Set.mem_preimage, (A.chart k₀).left_inv hk₀s]
    exact hk's
  have hd : HasFDerivAt ((A.chart k' ∘ (A.chart k₀).symm) ∘ F ∘ insZero a)
      ((fderiv ℂ (A.chart k' ∘ (A.chart k₀).symm) (F (insZero a z))).comp
        ((fderiv ℂ F (insZero a z)).comp (insZero a))) z :=
    HasFDerivAt.comp z hTa.differentiableAt.hasFDerivAt
      (HasFDerivAt.comp z hFa.differentiableAt.hasFDerivAt (insZero a).hasFDerivAt)
  have heq : (A.chart k' ∘ (μ ∘ Subtype.val) ∘ (C.chart j).symm) =ᶠ[𝓝 z]
      ((A.chart k' ∘ (A.chart k₀).symm) ∘ F ∘ insZero a) := by
    filter_upwards [holoMap_preimage_mem_nhds (holoMap_comp hμ hC) j k₀ hz hk₀s] with v hv
    have h1 : ((C.chart j).symm v).1 = χ.symm (insZero a v) := hsymm v hv.1
    have h2 : μ (χ.symm (insZero a v)) ∈ (A.chart k₀).source := h1 ▸ hv.2
    simp only [Function.comp_apply, hF, h1, (A.chart k₀).left_inv h2]
  rw [(hd.congr_of_eventuallyEq heq).fderiv]
  refine lt_of_le_of_lt (finrank_range_comp_le
    (fderiv ℂ (A.chart k' ∘ (A.chart k₀).symm) (F (insZero a z))).toLinearMap
    (fderiv ℂ F (insZero a z)).toLinearMap (insZero a).toLinearMap
    (LinearMap.ker (LinearMap.proj a)) ?_) hlt
  intro x
  simp [insZero_apply]
end GlobalTheory.SNCRankDrop
