-- Prove2me | solution 1 for RootFieldNumerics.A1.compare_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:20:40.603252+00:00
-- url     : https://prove2.me/submissions/063c16e1-ebe5-497a-b246-f4779efe9b92

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_20.hex_f7.Thm_RootFieldNumerics_A1_levi_base
import Theorems.hex_0c.hex_a1.Thm_ReciprocityTheory_AnForm_M_two_le_infty
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_54.hex_78.Thm_ReciprocityTheory_AnForm_levi_smul_dir
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution {A : FinHolAtlas e X} {Ω Q : LocPot X} (hΩ : IsPotential A Ω)
    (hpos : IsPosPot A Ω) (hQ : IsPotential A Q) (p : X) (j : Fin A.n)
    (hp : p ∈ (A.chart j).source) :
    ∃ r > 0, ∃ m : ℝ, ∀ y ∈ Metric.ball (A.chart j p) r, y ∈ (A.chart j).target → ∀ u : Fin e → ℂ,
        dl A Q j y u ≤ m * dl A Ω j y u := by
  set c := A.chart j with hc
  set O := c.target ∩ c.symm ⁻¹' (Ω.U p ∩ Q.U p) with hO
  have hOo : IsOpen O :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target ((Ω.isOpen_U p).inter (Q.isOpen_U p))
  have hpO : c p ∈ O := ⟨c.map_source hp, by
    simp only [Set.mem_preimage, c.left_inv hp]; exact ⟨Ω.mem_U p, Q.mem_U p⟩⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo _ hpO
  have hcb : Metric.closedBall (c p) (r / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrO
  have hΩs : ContDiffOn ℝ 2 (Ω.φ p ∘ c.symm) O :=
    ((hΩ.1 p j).mono (fun y hy => ⟨hy.1, hy.2.1⟩)).of_le two_le_infty
  have hws : ContDiffOn ℝ 2 (Q.φ p ∘ c.symm) O :=
    ((hQ.1 p j).mono (fun y hy => ⟨hy.1, hy.2.2⟩)).of_le two_le_infty
  set K := Metric.closedBall (c p) (r / 2) ×ˢ Metric.sphere (0 : Fin e → ℂ) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKO : K ⊆ O ×ˢ Set.univ := Set.prod_mono hcb (Set.subset_univ _)
  have hpos' : ∀ q ∈ K, 0 < levi (Ω.φ p ∘ c.symm) q.1 q.2 := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    refine hpos p j y ⟨(hcb hy).1, (hcb hy).2.1⟩ u ?_
    rintro rfl
    simp at hu
  have hcont : ContinuousOn (fun q : (Fin e → ℂ) × (Fin e → ℂ) =>
      levi (Q.φ p ∘ c.symm) q.1 q.2 / levi (Ω.φ p ∘ c.symm) q.1 q.2) K :=
    ((continuousOn_levi hOo hws).mono hKO).div ((continuousOn_levi hOo hΩs).mono hKO)
      (fun q hq => (hpos' q hq).ne')
  obtain ⟨m, hm⟩ := hKc.bddAbove_image hcont
  refine ⟨r / 2, by linarith, m, fun y hy' hyt u => ?_⟩
  have hy := Metric.ball_subset_closedBall hy'
  rw [← levi_base hΩ p j hyt (hcb hy).2.1, ← levi_base hQ p j hyt (hcb hy).2.2]
  rcases eq_or_ne u 0 with rfl | hu
  · simp [levi_zero]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    obtain ⟨v, hv'⟩ : ∃ v : Fin e → ℂ, v = ‖u‖⁻¹ • u := ⟨_, rfl⟩
    have hv : v ∈ Metric.sphere (0 : Fin e → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hv', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hq : (y, v) ∈ K := ⟨hy, hv⟩
    have h1 : levi (Q.φ p ∘ c.symm) y v / levi (Ω.φ p ∘ c.symm) y v ≤ m := hm ⟨(y, v), hq, rfl⟩
    have h2 := hpos' _ hq
    have h3 : levi (Q.φ p ∘ c.symm) y v ≤ m * levi (Ω.φ p ∘ c.symm) y v := by
      rwa [div_le_iff₀ h2] at h1
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖u‖ := ⟨_, rfl⟩
    have huv : u = s • v := by
      rw [hs, hv', smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [huv, levi_smul_dir, levi_smul_dir]
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
end RootFieldNumerics.A1
