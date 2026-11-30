-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_trunc_smooth_psh_ad98d77219d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:21.246307+00:00
-- url     : https://prove2.me/submissions/6f360b9b-9e19-4d2a-8899-a6466989f296

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_24.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncSmooth
import Theorems.hex_66.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_contDiffAt_regMax_trunc_04b413eb85b2
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_congr)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh pot_contDiffAt_two)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X)
    (Om : KaehlerForm A) {W : Set X} (hW : IsOpen W) {u : X → ℝ} (hu : A.SmoothOn W u)
    (hnn : FormNonneg A W (potForm Om.pot u)) (c : ℝ) {η : ℝ} (hη : 0 < η) (v : X → ℝ)
    (hvW : ∀ p ∈ W, v p = regMax η ![u p, c] - η)
    (hvC : ∀ p ∉ W, ∃ N : Set X, IsOpen N ∧ p ∈ N ∧ ∃ κ : ℝ, ∀ q ∈ N, v q = κ) :
    A.Smooth v ∧ IsPsh A (potForm Om.pot v) := by

  have hE1 : ∀ j y, y ∈ (A.chart j).target → (A.chart j).symm y ∈ W →
      ∀ᶠ z in 𝓝 y, v ((A.chart j).symm z) = regMax η ![u ((A.chart j).symm z), c] - η := by
    intro j y hy hyW
    filter_upwards [((A.chart j).isOpen_inter_preimage_symm hW).mem_nhds ⟨hy, hyW⟩] with z hz
    exact hvW _ hz.2

  have hE2 : ∀ j y, y ∈ (A.chart j).target → (A.chart j).symm y ∉ W →
      ∃ κ : ℝ, ∀ᶠ z in 𝓝 y, v ((A.chart j).symm z) = κ := by
    intro j y hy hyW
    obtain ⟨N, hN, hpN, κ, hκ⟩ := hvC _ hyW
    exact ⟨κ, by
      filter_upwards [((A.chart j).isOpen_inter_preimage_symm hN).mem_nhds ⟨hy, hpN⟩] with z hz
      exact hκ _ hz.2⟩
  have hOW : ∀ j, IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' W) := fun j =>
    (A.chart j).isOpen_inter_preimage_symm hW
  refine ⟨fun j y hy => ?_, fun x j y hy w => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    by_cases hyW : (A.chart j).symm y ∈ W
    · exact (contDiffAt_regMax_trunc le_rfl c hη
        ((hu j).contDiffAt ((hOW j).mem_nhds ⟨hy.1, hyW⟩))).congr_of_eventuallyEq (hE1 j y hy.1 hyW)
    · obtain ⟨κ, hκ⟩ := hE2 j y hy.1 hyW
      exact contDiffAt_const.congr_of_eventuallyEq hκ
  · have hyU : (A.chart j).symm y ∈ Om.pot.U x := hy.2.1
    have hf := pot_contDiffAt_two Om.isPot x j hy.1 hyU
    have h1 : 0 ≤ levi (Om.pot.φ x ∘ (A.chart j).symm) y w := Om.isPsh x j y ⟨hy.1, hyU⟩ w
    show 0 ≤ levi (fun z => Om.pot.φ x ((A.chart j).symm z) + v ((A.chart j).symm z)) y w
    by_cases hyW : (A.chart j).symm y ∈ W
    · have hcg : (fun z => Om.pot.φ x ((A.chart j).symm z) + v ((A.chart j).symm z)) =ᶠ[𝓝 y]
          fun z => (Om.pot.φ x ∘ (A.chart j).symm) z +
            (regMax η ![(u ∘ (A.chart j).symm) z, c] - η) := by
        filter_upwards [hE1 j y hy.1 hyW] with z hz
        simp only [Function.comp, hz]
      rw [levi_congr hcg]
      exact levi_regMax_trunc (hOW j) ⟨hy.1, hyW⟩ c hη hf
        (contDiffOn_infty.1 (hu j) 2) w h1 (hnn x j y ⟨hy.1, hyW, hyU, Set.mem_univ _⟩ w)
    · obtain ⟨κ, hκ⟩ := hE2 j y hy.1 hyW
      have hcg : (fun z => Om.pot.φ x ((A.chart j).symm z) + v ((A.chart j).symm z)) =ᶠ[𝓝 y]
          fun z => (Om.pot.φ x ∘ (A.chart j).symm) z + κ := by
        filter_upwards [hκ] with z hz
        simp only [Function.comp, hz]
      rw [levi_congr hcg, levi_add_const]
      exact h1
end GroundTheory.Heights₂.Heights.AnalyticLimit
