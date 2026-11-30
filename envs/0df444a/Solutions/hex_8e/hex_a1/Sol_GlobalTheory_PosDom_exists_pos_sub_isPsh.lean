-- Prove2me | solution 1 for GlobalTheory.PosDom.exists_pos_sub_isPsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:22.73998+00:00
-- url     : https://prove2.me/submissions/5d3e05a2-aada-434d-8c96-dfaff87a96b7

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Theorems.hex_34.hex_3f.Thm_GlobalTheory_PosDom_two_le_top
import Theorems.hex_09.hex_52.Thm_GlobalTheory_PosDom_levi_base_change
import Theorems.hex_7e.hex_0e.Thm_GlobalTheory_PosDom_local_ratio
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PosDom
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (P Ω : LocPot X) (hP : IsPotential A P) (hpos : IsPosPot A P)
    (hΩ : IsPotential A Ω) : ∃ k : ℝ, 0 < k ∧ IsPsh A (P + Ω.rsmul (-k)) := by
  classical
  have hsrc : ∀ p, p ∈ (A.chart (chartIdx A p)).source :=
    fun p => Classical.choose_spec (A.cover p)
  have key := fun p => local_ratio A P Ω hP hpos hΩ p (chartIdx A p) (hsrc p)
  choose r hr m hsub hbd using key
  let V : X → Set X := fun p => (A.chart (chartIdx A p)).source ∩
    (A.chart (chartIdx A p)) ⁻¹' Metric.ball (A.chart (chartIdx A p) p) (r p)
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    (A.chart _).continuousOn.isOpen_inter_preimage (A.chart _).open_source Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => Set.mem_iUnion.2 ⟨p, hsrc p, Metric.mem_ball_self (hr p)⟩)
  set C := ∑ p ∈ t, |m p| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => abs_nonneg (m i))
  refine ⟨1 / (1 + C), by positivity, ?_⟩
  set κ := 1 / (1 + C) with hκ
  have hκ0 : 0 < κ := by positivity
  intro x i y hy v
  obtain ⟨hyi, hyU⟩ := hy
  have hqxP : (A.chart i).symm y ∈ P.U x := hyU.1
  have hqxΩ : (A.chart i).symm y ∈ Ω.U x := hyU.2
  set q := (A.chart i).symm y with hq
  obtain ⟨p, hpt, hqV⟩ : ∃ p ∈ t, q ∈ V p := by
    simpa using ht (Set.mem_univ q)
  set j := chartIdx A p with hj
  set c := A.chart j with hc
  have hqs : q ∈ c.source := hqV.1
  have hqb : c q ∈ Metric.ball (c p) (r p) := hqV.2
  have hcqO := hsub p (Metric.ball_subset_closedBall hqb)
  have hcqt : c q ∈ c.target := c.map_source hqs
  have hsc : c.symm (c q) = q := c.left_inv hqs
  have hqp : q ∈ P.U p ∩ Ω.U p := by
    have := hcqO.2; rwa [Set.mem_preimage, hsc] at this
  set τ := c ∘ (A.chart i).symm with hτd
  have hτ : AnalyticAt ℂ τ y := A.holo i j y ⟨hyi, hqs⟩
  have hτy : τ y = c q := rfl
  let F : X → ℝ := fun z => P.φ x z + -κ * Ω.φ x z
  change 0 ≤ levi (F ∘ (A.chart i).symm) y v
  have hgerm : F ∘ (A.chart i).symm =ᶠ[𝓝 y] (F ∘ c.symm) ∘ τ := by
    have : ∀ᶠ y' in 𝓝 y, (A.chart i).symm y' ∈ c.source :=
      ((A.chart i).continuousAt_symm hyi).preimage_mem_nhds (c.open_source.mem_nhds hqs)
    filter_upwards [this] with y' hy'
    simp only [Function.comp_apply, τ, c.left_inv hy']
  have hPx : ContDiffAt ℝ 2 (P.φ x ∘ c.symm) (c q) :=
    ((hP.1 x j).of_le two_le_top).contDiffAt
      ((c.continuousOn_symm.isOpen_inter_preimage c.open_target (P.isOpen_U x)).mem_nhds
        ⟨hcqt, by simp only [Set.mem_preimage, hsc]; exact hqxP⟩)
  have hΩx : ContDiffAt ℝ 2 (Ω.φ x ∘ c.symm) (c q) :=
    ((hΩ.1 x j).of_le two_le_top).contDiffAt
      ((c.continuousOn_symm.isOpen_inter_preimage c.open_target (Ω.isOpen_U x)).mem_nhds
        ⟨hcqt, by simp only [Set.mem_preimage, hsc]; exact hqxΩ⟩)
  have hFA : ContDiffAt ℝ 2 (F ∘ c.symm) (c q) := hPx.add (contDiffAt_const.mul hΩx)
  rw [levi_congr hgerm, levi_comp v hτ (by rw [hτy]; exact hFA), hτy]
  set u := fderiv ℂ τ y v
  have hsplit : levi (F ∘ c.symm) (c q) u =
      levi (P.φ x ∘ c.symm) (c q) u + -κ * levi (Ω.φ x ∘ c.symm) (c q) u :=
    levi_add_smul (-κ) hPx hΩx u
  have hPeq := levi_base_change A P hP x p j (c q) hcqt
    (by rw [hsc]; exact hqxP) (by rw [hsc]; exact hqp.1) u
  have hΩeq := levi_base_change A Ω hΩ x p j (c q) hcqt
    (by rw [hsc]; exact hqxΩ) (by rw [hsc]; exact hqp.2) u
  have hLP : 0 ≤ levi (P.φ p ∘ c.symm) (c q) u := by
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0, levi_zero]
    · exact (hpos p j (c q) ⟨hcqt, hcqO.2.1⟩ u h0).le
  have hb := hbd p (c q) (Metric.ball_subset_closedBall hqb) u
  have hmC : |m p| ≤ C := Finset.single_le_sum (fun i _ => abs_nonneg (m i)) hpt
  have hκm : κ * |m p| ≤ 1 := by
    rw [hκ, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have h1 : levi (Ω.φ p ∘ c.symm) (c q) u ≤ |m p| * levi (P.φ p ∘ c.symm) (c q) u :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLP)
  have h2 : κ * levi (Ω.φ p ∘ c.symm) (c q) u ≤ levi (P.φ p ∘ c.symm) (c q) u := by
    calc κ * levi (Ω.φ p ∘ c.symm) (c q) u
        ≤ κ * (|m p| * levi (P.φ p ∘ c.symm) (c q) u) := mul_le_mul_of_nonneg_left h1 hκ0.le
      _ = (κ * |m p|) * levi (P.φ p ∘ c.symm) (c q) u := by ring
      _ ≤ 1 * levi (P.φ p ∘ c.symm) (c q) u := mul_le_mul_of_nonneg_right hκm hLP
      _ = _ := one_mul _
  rw [hsplit, hPeq, hΩeq]
  linarith
end GlobalTheory.PosDom
