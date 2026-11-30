-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailChernBound.chern_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:19.316102+00:00
-- url     : https://prove2.me/submissions/bf172a8b-3e9c-4f25-a2d1-f9f8e3529511

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
namespace ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
namespace TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]
private theorem levi_rsmul_lemma (φ : (Fin e → ℂ) → ℝ) (z w : Fin e → ℂ) (t : ℝ) :
    levi φ z (t • w) = t ^ 2 * levi φ z w := by
  unfold levi
  rw [smul_comm Complex.I t w]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
end TailChernBound
namespace TailBoundAlt
end TailBoundAlt
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.P.TailChernBound
theorem _root_.solution (A : FinHolAtlas e X) (Θ L : LocPot X) (hΘ : IsPotential A Θ)
    (hpos : IsPosPot A Θ) (hL : IsPotential A L) (p : X) (j : Fin A.n)
    (hp : p ∈ (A.chart j).source) :
    ∃ r > 0, ∃ m : ℝ, Metric.closedBall (A.chart j p) r ⊆
        (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p) ∧
      ∀ y ∈ Metric.closedBall (A.chart j p) r, ∀ u : Fin e → ℂ,
        |levi (L.φ p ∘ (A.chart j).symm) y u| ≤ m * levi (Θ.φ p ∘ (A.chart j).symm) y u := by
  have hSo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) :=
    (A.chart j).isOpen_inter_preimage_symm ((Θ.isOpen_U p).inter (L.isOpen_U p))
  have haS : A.chart j p ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p) :=
    ⟨(A.chart j).map_source hp, by
      rw [Set.mem_preimage, (A.chart j).left_inv hp]; exact ⟨Θ.mem_U p, L.mem_U p⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo _ haS
  have hcb : Metric.closedBall (A.chart j p) (ε / 2) ⊆
      (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hΘs : ContDiffOn ℝ 2 (Θ.φ p ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) := by
    have h : ContDiffOn ℝ ∞ (Θ.φ p ∘ (A.chart j).symm)
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) := (hΘ.1 p j).mono
      (Set.inter_subset_inter_right _ (Set.preimage_mono Set.inter_subset_left))
    exact_mod_cast contDiffOn_infty.1 h 2
  have hLs : ContDiffOn ℝ 2 (L.φ p ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) := by
    have h : ContDiffOn ℝ ∞ (L.φ p ∘ (A.chart j).symm)
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) := (hL.1 p j).mono
      (Set.inter_subset_inter_right _ (Set.preimage_mono Set.inter_subset_right))
    exact_mod_cast contDiffOn_infty.1 h 2
  have hcF := continuousOn_levi hSo hΘs
  have hcH := continuousOn_levi hSo hLs
  have hK : IsCompact (Metric.closedBall (A.chart j p) (ε / 2) ×ˢ
      Metric.sphere (0 : Fin e → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKS : Metric.closedBall (A.chart j p) (ε / 2) ×ˢ Metric.sphere (0 : Fin e → ℂ) 1 ⊆
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U p ∩ L.U p)) ×ˢ Set.univ :=
    Set.prod_mono hcb (Set.subset_univ _)
  obtain ⟨c, hc, hcmin⟩ : ∃ c > 0, ∀ q ∈ Metric.closedBall (A.chart j p) (ε / 2) ×ˢ
      Metric.sphere (0 : Fin e → ℂ) 1, c ≤ levi (Θ.φ p ∘ (A.chart j).symm) q.1 q.2 := by
    by_cases hK0 : (Metric.closedBall (A.chart j p) (ε / 2) ×ˢ
        Metric.sphere (0 : Fin e → ℂ) 1).Nonempty
    · obtain ⟨q0, hq0K, hmin⟩ := hK.exists_isMinOn hK0 (hcF.mono hKS)
      have hq0 : q0.2 ≠ 0 := fun h0 => by
        have h1 := hq0K.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at h1
        exact zero_ne_one h1
      exact ⟨_, hpos p j q0.1 ⟨(hcb hq0K.1).1, (hcb hq0K.1).2.1⟩ q0.2 hq0,
        fun q hq => isMinOn_iff.1 hmin q hq⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ hK0⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcH.mono hKS)
  refine ⟨ε / 2, by positivity, M / c, hcb, fun y hy u => ?_⟩
  by_cases hu : u = 0
  · subst hu
    simp [levi_zero]
  have ht : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨u0, hu0def⟩ : ∃ u0 : Fin e → ℂ, u0 = (‖u‖⁻¹ : ℝ) • u := ⟨_, rfl⟩
  have hu_eq : u = ‖u‖ • u0 := by
    rw [hu0def, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hu0 : u0 ∈ Metric.sphere (0 : Fin e → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu0def]
    exact norm_smul_inv_norm hu
  have hH0 : |levi (L.φ p ∘ (A.chart j).symm) y u0| ≤ M := by
    have h1 := hM (y, u0) ⟨hy, hu0⟩
    simpa [Real.norm_eq_abs] using h1
  have hF0 : c ≤ levi (Θ.φ p ∘ (A.chart j).symm) y u0 := hcmin (y, u0) ⟨hy, hu0⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hH0
  have e1 : levi (L.φ p ∘ (A.chart j).symm) y u =
      ‖u‖ ^ 2 * levi (L.φ p ∘ (A.chart j).symm) y u0 := by
    rw [← levi_rsmul_lemma]
    congr 1
  have e2 : levi (Θ.φ p ∘ (A.chart j).symm) y u =
      ‖u‖ ^ 2 * levi (Θ.φ p ∘ (A.chart j).symm) y u0 := by
    rw [← levi_rsmul_lemma]
    congr 1
  rw [e1, e2, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hMc : M ≤ M / c * levi (Θ.φ p ∘ (A.chart j).symm) y u0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hF0 hM0
  calc ‖u‖ ^ 2 * |levi (L.φ p ∘ (A.chart j).symm) y u0|
      ≤ ‖u‖ ^ 2 * M := mul_le_mul_of_nonneg_left hH0 (sq_nonneg _)
    _ ≤ ‖u‖ ^ 2 * (M / c * levi (Θ.φ p ∘ (A.chart j).symm) y u0) :=
        mul_le_mul_of_nonneg_left hMc (sq_nonneg _)
    _ = M / c * (‖u‖ ^ 2 * levi (Θ.φ p ∘ (A.chart j).symm) y u0) := by ring
end ReciprocityTheory.AnForm.P.TailChernBound
