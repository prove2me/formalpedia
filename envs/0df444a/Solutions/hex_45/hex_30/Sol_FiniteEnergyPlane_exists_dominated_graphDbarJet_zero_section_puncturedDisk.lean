-- Prove2me | solution 1 for FiniteEnergyPlane.exists_dominated_graphDbarJet_zero_section_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:28:58.129871+00:00
-- url     : https://prove2.me/submissions/28bf34ff-98b0-48c2-bf65-e8659654126c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Theorems.hex_d9.hex_fe.Thm_FiniteEnergyPlane_contDiffOn_jtilde_param
import Theorems.hex_a9.hex_79.Thm_FiniteEnergyPlane_contDiffOn_graphDbarJet_param
import Theorems.hex_5e.hex_b2.Thm_FiniteEnergyPlane_exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture
import Theorems.hex_cc.hex_f7.Thm_FiniteEnergyPlane_memLp_cylWeight_rpow



/-!
# ED leaf EB 45301441: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

noncomputable section

namespace EBG

lemma cylWeight_pos (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z := by
  unfold cylWeight
  refine Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz hw

lemma cylWeight_nonneg (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z := by
  unfold cylWeight
  exact Finset.prod_nonneg fun w _ => norm_nonneg _

lemma cylWeight_continuous (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finset_prod _ fun w _ => (continuous_id.sub continuous_const).norm

abbrev L1 := ℂ [×1]→L[ℝ] ℂ
abbrev L2 := ℂ [×2]→L[ℝ] ℂ

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- `(z, p) ↦ (p, z, 0, 0, 0)`. -/
def jetIn (x : ℂ × Λ) : Λ × ℂ × ℂ × L1 × L2 := (x.2, x.1, 0, 0, 0)

lemma jet_contDiffOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (Φ : ℂ × ℂ → V 1) (Γ₀ : Finset ℂ) (R c : ℝ) (hc : 0 < c)
    (hΦs : ContDiffOn ℝ ∞ Φ ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c))
    (hbij : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c,
      Φ (z, b) ≠ 0 ∧ Function.Bijective (fderiv ℝ Φ (z, b))) :
    ContDiffOn ℝ ∞ (fun x : ℂ × Λ => graphDbarJet Φ (Jtilde H (J x.2)) Γ₀ x.1 0 0 0)
      ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ (univ : Set Λ)) := by
  have hWo : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hSM := contDiffOn_graphDbarJet_param Φ _ hWo hΦs
    (fun q hq => (hbij q.1 hq.1 q.2 hq.2).2) (fun p => Jtilde H (J p)) {y | y ≠ 0}
    isOpen_ne (contDiffOn_jtilde_param H hH J hsmooth)
    (fun q hq => (hbij q.1 hq.1 q.2 hq.2).1) Γ₀
  have hg : ContDiff ℝ ∞ (jetIn (Λ := Λ)) := by unfold jetIn; fun_prop
  have heq : (fun x : ℂ × Λ => graphDbarJet Φ (Jtilde H (J x.2)) Γ₀ x.1 0 0 0) =
      (fun x : Λ × ℂ × ℂ × L1 × L2 =>
        graphDbarJet Φ (Jtilde H (J x.1)) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∘ jetIn := rfl
  rw [heq]
  refine hSM.comp hg.contDiffOn ?_
  intro x hx
  exact ⟨⟨hx.1, mem_ball_self hc⟩, hx.1.2⟩

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact WithTop.coe_le_coe.2 le_top

theorem eb_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ g : ℂ → ℝ, MemLp g 4 (cylDiskMeasure Γ₀) ∧
      (∀ p ∈ ball p₀ r, ContinuousOn (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0)
        (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ContDiffOn ℝ 2 (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) (ball p₀ r) ∧
        ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ g z := by
  obtain ⟨hc, R, hR, hΦs, hbij, -⟩ := id hΦ
  have hF := jet_contDiffOn H hH J hsmooth Φ Γ₀ R c hc hΦs hbij
  have hUo : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ (univ : Set Λ)) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_univ
  have hD : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    fun z hz => ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz.1).trans hR), hz.2⟩
  -- the bounds near each puncture
  have hE : ∀ w ∈ Γ₀, ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ β > (0 : ℝ), ∃ K : ℝ, ∃ m > (0 : ℝ),
      ε ≤ 1 ∧ 0 ≤ K ∧ ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < ε →
        m * ‖z - w‖ ≤ cylWeight Γ₀ z ∧ ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤
            K * ‖z - w‖ ^ β := by
    intro w hw
    obtain ⟨Q, -, hQw⟩ := hend₀ w hw
    obtain ⟨ε₁, hε₁, r, hr, β, hβ, K, hK⟩ :=
      exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture H hH e ρ z₀ J hsmooth p₀
        (hcomp p₀ hp₀) Γ₀ u₀ hu₀ c Φ hΦ w hw Q hQw
    have hev : ∀ᶠ z in 𝓝 w, ∀ w' ∈ Γ₀.erase w, ‖w - w'‖ / 2 < ‖z - w'‖ := by
      rw [Filter.eventually_all_finset]
      intro w' hw'
      have hne : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw').symm)
      have ht : Tendsto (fun z : ℂ => ‖z - w'‖) (𝓝 w) (𝓝 ‖w - w'‖) :=
        ((continuous_id.sub continuous_const).norm.tendsto w)
      exact ht.eventually_const_lt (by linarith)
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (min ε₁ 1) η, lt_min (lt_min hε₁ one_pos) hη, r, hr, β, hβ, max K 0,
      ∏ w' ∈ Γ₀.erase w, ‖w - w'‖ / 2, ?_, (min_le_left _ _).trans (min_le_right _ _),
      le_max_right _ _, ?_⟩
    · refine Finset.prod_pos fun w' hw' => ?_
      have hne : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw').symm)
      linarith
    · intro z hz0 hzε
      have hzε₁ : ‖z - w‖ < ε₁ := hzε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hzη : dist z w < η := by
        rw [dist_eq_norm]; exact hzε.trans_le (min_le_right _ _)
      refine ⟨?_, fun p hp k hk => (hK z hz0 hzε₁ p hp k hk).trans ?_⟩
      · have hsplit := Finset.mul_prod_erase Γ₀ (fun w' => ‖z - w'‖) hw
        unfold cylWeight
        rw [← hsplit, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine Finset.prod_le_prod (fun w' hw' => ?_) (fun w' hw' => (hηb hzη w' hw').le)
        have := norm_nonneg (w - w')
        linarith
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  choose! ε hε r hr β hβ K m hm hε1 hK0 hb using hE
  -- the bounds away from the punctures
  set Kc := closedBall (0 : ℂ) 1 \ ⋃ w ∈ Γ₀, ball w (ε w) with hKcdef
  have hKc : IsCompact Kc :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun w _ => isOpen_ball)
  have hKΓ : ∀ z ∈ Kc, z ∉ (Γ₀ : Set ℂ) := by
    intro z hz hzΓ
    exact hz.2 (mem_biUnion hzΓ (mem_ball_self (hε z hzΓ)))
  have hKU : ∀ z ∈ Kc, (z, p₀) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ (univ : Set Λ) := by
    intro z hz
    refine ⟨⟨?_, hKΓ z hz⟩, mem_univ _⟩
    exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hR)
  obtain ⟨δ', hδ', M', hM'⟩ := DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact _
    hUo 2 (fun x : ℂ × Λ => graphDbarJet Φ (Jtilde H (J x.2)) Γ₀ x.1 0 0 0)
    (hF.of_le two_le_infty) Kc hKc p₀ hKU
  have hmin : ∃ m₀ > (0 : ℝ), ∀ z ∈ Kc, m₀ ≤ cylWeight Γ₀ z := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨z', hz', hmin'⟩ := hKc.exists_isMinOn hne (cylWeight_continuous Γ₀).continuousOn
      exact ⟨_, cylWeight_pos Γ₀ (hKΓ z' hz'), fun z hz => hmin' hz⟩
    · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨m₀, hm₀, hm₀b⟩ := hmin
  -- the global constants
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = Γ₀.inf' hΓ₀ β := ⟨_, rfl⟩
  have hβ₀p : 0 < β₀ := hβ₀ ▸ (Finset.lt_inf'_iff hΓ₀).2 fun w hw => hβ w hw
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min δ' (Γ₀.inf' hΓ₀ r) := ⟨_, rfl⟩
  have hr₀p : 0 < r₀ := hr₀ ▸ lt_min hδ' ((Finset.lt_inf'_iff hΓ₀).2 fun w hw => hr w hw)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max (max M' 0 / m₀ ^ β₀)
      (Γ₀.sup' hΓ₀ fun w => K w / m w ^ β₀) := ⟨_, rfl⟩
  refine ⟨r₀, hr₀p, fun z => C₀ * cylWeight Γ₀ z ^ β₀,
    (memLp_cylWeight_rpow Γ₀ β₀ hβ₀p).const_mul C₀, ?_, ?_⟩
  · intro p _
    have hc' : Continuous fun z : ℂ => (z, p) := continuous_id.prodMk continuous_const
    have h := hF.continuousOn.comp hc'.continuousOn (fun z hz => ⟨hD z hz, mem_univ p⟩)
    exact h
  · intro z hz
    refine ⟨?_, ?_⟩
    · refine ((hF.comp (contDiff_prodMk_right z).contDiffOn ?_).of_le two_le_infty).mono
        (subset_univ _)
      intro p _
      exact ⟨hD z hz, mem_univ _⟩
    · intro p hp k hk
      have hW0 : 0 ≤ cylWeight Γ₀ z := cylWeight_nonneg Γ₀ z
      by_cases hzw : ∃ w ∈ Γ₀, z ∈ ball w (ε w)
      · obtain ⟨w, hw, hzw⟩ := hzw
        have hne : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; exact hz.2 hw))
        have hzε : ‖z - w‖ < ε w := by simpa [dist_eq_norm] using hzw
        have hpw : p ∈ ball p₀ (r w) :=
          ball_subset_ball (hr₀ ▸ (min_le_right _ _).trans (Finset.inf'_le _ hw)) hp
        obtain ⟨hlow, hbd⟩ := hb w hw z hne hzε
        refine (hbd p hpw k hk).trans ?_
        have hβle : β₀ ≤ β w := hβ₀ ▸ Finset.inf'_le _ hw
        have h1 : ‖z - w‖ ^ β w ≤ ‖z - w‖ ^ β₀ :=
          Real.rpow_le_rpow_of_exponent_ge hne (hzε.trans_le (hε1 w hw)).le hβle
        have h2 : ‖z - w‖ ≤ cylWeight Γ₀ z / m w := by
          rw [le_div_iff₀ (hm w hw), mul_comm]; exact hlow
        have h3 : ‖z - w‖ ^ β₀ ≤ (cylWeight Γ₀ z / m w) ^ β₀ :=
          Real.rpow_le_rpow (norm_nonneg _) h2 hβ₀p.le
        have h4 : (cylWeight Γ₀ z / m w) ^ β₀ = cylWeight Γ₀ z ^ β₀ / m w ^ β₀ :=
          Real.div_rpow hW0 (hm w hw).le _
        have hmβ : 0 < m w ^ β₀ := Real.rpow_pos_of_pos (hm w hw) _
        have hCw : K w / m w ^ β₀ ≤ C₀ :=
          hC₀ ▸ (Finset.le_sup' (fun w => K w / m w ^ β₀) hw).trans (le_max_right _ _)
        calc K w * ‖z - w‖ ^ β w ≤ K w * (cylWeight Γ₀ z ^ β₀ / m w ^ β₀) := by
              rw [← h4]; exact mul_le_mul_of_nonneg_left (h1.trans h3) (hK0 w hw)
          _ = (K w / m w ^ β₀) * cylWeight Γ₀ z ^ β₀ := by ring
          _ ≤ C₀ * cylWeight Γ₀ z ^ β₀ :=
              mul_le_mul_of_nonneg_right hCw (Real.rpow_nonneg hW0 _)
      · have hzK : z ∈ Kc := by
          refine ⟨ball_subset_closedBall hz.1, ?_⟩
          simp only [mem_iUnion]
          rintro ⟨w, hw, h⟩
          exact hzw ⟨w, hw, h⟩
        have hpδ : p ∈ ball p₀ δ' := ball_subset_ball (hr₀ ▸ min_le_left _ _) hp
        refine (hM' z hzK p hpδ k hk).trans ?_
        have hmβ : 0 < m₀ ^ β₀ := Real.rpow_pos_of_pos hm₀ _
        have h5 : m₀ ^ β₀ ≤ cylWeight Γ₀ z ^ β₀ :=
          Real.rpow_le_rpow hm₀.le (hm₀b z hzK) hβ₀p.le
        have hC : max M' 0 / m₀ ^ β₀ ≤ C₀ := hC₀ ▸ le_max_left _ _
        calc M' ≤ max M' 0 := le_max_left _ _
          _ = (max M' 0 / m₀ ^ β₀) * m₀ ^ β₀ := by field_simp
          _ ≤ (max M' 0 / m₀ ^ β₀) * cylWeight Γ₀ z ^ β₀ :=
              mul_le_mul_of_nonneg_left h5 (div_nonneg (le_max_right _ _) hmβ.le)
          _ ≤ C₀ * cylWeight Γ₀ z ^ β₀ :=
              mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hW0 _)

end EBG

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ g : ℂ → ℝ, MemLp g 4 (cylDiskMeasure Γ₀) ∧
      (∀ p ∈ ball p₀ r, ContinuousOn (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0)
        (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ContDiffOn ℝ 2 (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) (ball p₀ r) ∧
        ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ g z :=
  FiniteEnergyPlane.EBG.eb_main H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
