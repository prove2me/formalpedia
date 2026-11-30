-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.top_sub_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:28:28.54122+00:00
-- url     : https://prove2.me/submissions/6c84a45f-caf3-47c4-b977-e4a9b5dfe311

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Theorems.hex_bb.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_fam_degZero
import Theorems.hex_d6.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_ofCone_tensor
import Theorems.hex_91.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_smooth_ofCone
import Theorems.hex_5a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_smooth_ratio
import Theorems.hex_30.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_comp_perm
import Theorems.hex_b4.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_fam_succAbove
import Theorems.hex_da.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_fam_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (I : AllFam) (hI : I.IsFamily) {x : Ix κ → Ω} {m₀ m₁ : ConeMetric ℂ (Ix κ)}
    {μ : Measure (Ix κ → ℂ)} (hg₀ : IsGood D x m₀ μ) (hg₁ : IsGood D x m₁ μ) :
    top I x m₁ D - top I x m₀ D = ∑ i ∈ Finset.range (D + 1),
      ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ x) (mixPot m₀ m₁ D i) (logRatio m₀ m₁) := by
  have h₀ : IsSmoothMetric m₀ := hg₀.semipos.1
  have h₁ : IsSmoothMetric m₁ := hg₁.semipos.1
  have hP := hg₀.arith
  obtain ⟨hperm, hadd, -⟩ := hI Unit (GlobalTheory κ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun i => I Unit (GlobalTheory κ) (coordIdeal ℤ x) (D + 1) (tele_fam m₀ m₁ (D + 1) i) :=
    ⟨_, rfl⟩
  have hF0 : F 0 = top I x m₀ D := by
    rw [hF, top]
    show I Unit (GlobalTheory κ) (coordIdeal ℤ x) (D + 1) (tele_fam m₀ m₁ (D + 1) 0) = _
    congr 1
    try (funext j; simp [tele_fam])
  have hFD : F (D + 1) = top I x m₁ D := by
    rw [hF, top]
    show I Unit (GlobalTheory κ) (coordIdeal ℤ x) (D + 1) (tele_fam m₀ m₁ (D + 1) (D + 1)) = _
    congr 1
    try (funext j; simp [tele_fam, j.isLt])
  have hstep : ∀ i ∈ Finset.range (D + 1), F (i + 1) - F i =
      ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ x) (mixPot m₀ m₁ D i) (logRatio m₀ m₁) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsm : ∀ k j, IsSmoothHerm (tele_fam m₀ m₁ (D + 1) k j) := tele_fam_smooth h₀ h₁ (D + 1)
    have hσ : ∀ k, F k = I Unit (GlobalTheory κ) (coordIdeal ℤ x) (D + 1)
        (tele_fam m₀ m₁ (D + 1) k ∘ tele_perm ⟨i, hi⟩) := by
      intro k
      rw [hF]
      exact (hperm _ _ _ _ hP (hsm k)).symm
    rw [hσ (i + 1), hσ i, tele_comp_perm, tele_comp_perm,
      tele_fam_succAbove m₀ m₁ D i hi (i + 1) (Or.inr rfl), tele_fam_succAbove m₀ m₁ D i hi i (Or.inl rfl)]
    have e1 : tele_fam m₀ m₁ (D + 1) (i + 1) ⟨i, hi⟩ = HermLine.ofCone m₁ := by simp [tele_fam]
    have e2 : tele_fam m₀ m₁ (D + 1) i ⟨i, hi⟩ = HermLine.ofCone m₀ := by simp [tele_fam]
    rw [e1, e2, tele_ofCone_tensor m₀ m₁, hadd _ _ _ _ _ hP (tele_fam_smooth h₀ h₁ D i)
      (tele_smooth_ofCone h₀) (tele_smooth_ratio h₀ h₁), add_sub_cancel_left,
      fam_degZero I hI hP (tele_fam m₀ m₁ D i) (tele_fam_smooth h₀ h₁ D i) (ratioLine m₀ m₁)
        (tele_smooth_ratio h₀ h₁) rfl]
    congr 1
    all_goals first
      | rfl
      | (funext j z
         simp only [pot, mixPot, tele_fam]
         split_ifs <;> rfl)
  rw [← hFD, ← hF0, ← Finset.sum_range_sub F (D + 1)]
  exact Finset.sum_congr rfl hstep
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
