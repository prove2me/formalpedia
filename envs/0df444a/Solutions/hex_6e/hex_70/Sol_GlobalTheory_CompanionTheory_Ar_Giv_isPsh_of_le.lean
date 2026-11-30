-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.isPsh_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:20:30.279345+00:00
-- url     : https://prove2.me/submissions/b971c410-40e7-47a6-985e-adabb6530658

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Theorems.hex_8a.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_levi_split
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv
private theorem levi_sub_const' {ι : Type} [Fintype ι] (g : (ι → ℂ) → ℝ) (a : ℝ) (y w : ι → ℂ) :
    levi (fun z => g z - a) y w = levi g y w := by
  have h : fderiv ℝ (fun z => g z - a) = fderiv ℝ g := by
    funext z
    by_cases hg : DifferentiableAt ℝ g z
    · exact (hg.hasFDerivAt.sub_const a).fderiv
    · have hg' : ¬ DifferentiableAt ℝ (fun z => g z - a) z := fun h => hg (by simpa using h.add_const a)
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hg']
  unfold levi
  rw [h]
private theorem levi_zero' {ι : Type} [Fintype ι] (g : (ι → ℂ) → ℝ) (y : ι → ℂ) : levi g y 0 = 0 := by
  unfold levi
  simp
end GlobalTheory.CompanionTheory.Ar.Giv
end

set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Θ th : LocPot X) (u : X → ℝ) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ)
    (hth : IsPotential A th) (hu : A.Smooth u) (ε c a : ℝ) (hεc : ε ≤ c)
    (hP : IsPsh A (th + LocPot.ofFun u + Θ.rsmul ε)) (Q : LocPot X)
    (hU : ∀ x, Q.U x ⊆ th.U x ∩ Θ.U x)
    (hφ : ∀ x z, Q.φ x z = th.φ x z + u z + c * Θ.φ x z - a) : IsPsh A Q := by
  intro x j y hy w
  obtain ⟨hyt, hyQ⟩ := hy
  have hsub := hU x hyQ
  have hfun : Q.φ x ∘ (A.chart j).symm = fun z => (th.φ x ((A.chart j).symm z) + u ((A.chart j).symm z) +
      c * Θ.φ x ((A.chart j).symm z)) - a := by
    funext z
    simp only [Function.comp_apply, hφ]
  rw [hfun, levi_sub_const' (fun z => th.φ x ((A.chart j).symm z) + u ((A.chart j).symm z) +
      c * Θ.φ x ((A.chart j).symm z)) a y w,
    levi_split A Θ th u hΘ hth hu ε c x j y hyt hsub.1 hsub.2 w]
  have hmem : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (th + LocPot.ofFun u + Θ.rsmul ε).U x := by
    refine ⟨hyt, ?_⟩
    show (A.chart j).symm y ∈ th.U x ∩ Set.univ ∩ Θ.U x
    exact ⟨⟨hsub.1, trivial⟩, hsub.2⟩
  have hPs := hP x j y hmem w
  rcases eq_or_ne w 0 with rfl | hw
  · simp [levi_zero']
  · have hΘp := hpos x j y ⟨hyt, hsub.2⟩ w hw
    have hce : 0 ≤ c - ε := sub_nonneg.mpr hεc
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Giv
