-- Prove2me | solution 1 for GlobalTheory.FamilyFourier.hasSum_coef_mul_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:38.984333+00:00
-- url     : https://prove2.me/submissions/220d95ca-e811-435d-9176-fe6b1a1bbddd

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_8c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFourierExpansionHolomorphicTube
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_82.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansion
import Theorems.hex_3b.hex_9a.Thm_GlobalTheory_apply_add_intCast_vec_of_unit_periods
import Theorems.hex_3c.hex_4e.Thm_GlobalTheory_exists_fourier_expansion_tube


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FamilyFourier
namespace GlobalTheory.FamilyFourier
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ) (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h (cov U g))
    (hper : ∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P) :
    ∀ P ∈ cov U g, HasSum (fun n : Fin g → ℤ => coef h n P.1 * ch n P.2) (h P) := by
  rintro ⟨b, z⟩ hP
  have hb : b ∈ U := hP.1
  have hopen : IsOpen (cov U g) := hU.prod isOpen_univ
  set f : (Fin g → ℂ) → ℂ := fun w => h (b, w) with hfdef
  have hfd : Differentiable ℂ f := by
    intro w
    have hw : (b, w) ∈ cov U g := ⟨hb, Set.mem_univ _⟩
    have h1 : DifferentiableAt ℂ h (b, w) := hh.differentiableAt (hopen.mem_nhds hw)
    have h2 : DifferentiableAt ℂ (fun w' : Fin g → ℂ => ((b, w') : Pt E g)) w := by fun_prop
    exact h1.comp w h2
  have hunit : ∀ (i : Fin g) (w : Fin g → ℂ), f (w + Pi.single i 1) = f w := fun i w =>
    hper (b, w) ⟨hb, Set.mem_univ _⟩ i
  obtain ⟨a, hsum, hcoef⟩ := GlobalTheory.exists_fourier_expansion_tube (Fin g) Set.univ f isOpen_univ
    convex_univ hfd.differentiableOn
    (fun w _ m => GlobalTheory.apply_add_intCast_vec_of_unit_periods hunit m w)
  have ha : ∀ ν, a ν = coef h ν b := by
    intro ν
    rw [hcoef 0 (Set.mem_univ _) ν, coef]
    have hs : (Set.univ.pi fun _ : Fin g => Set.Ico (0:ℝ) 1) =ᵐ[(volume : Measure (Fin g → ℝ))]
        Set.Icc (0 : Fin g → ℝ) 1 := by
      rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
    rw [setIntegral_congr_set hs]
    · refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      simp only [hfdef, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
      congr 2
      ring
  have := hsum z (Set.mem_univ _)
  simpa [ha, ch] using this
end GlobalTheory.FamilyFourier
