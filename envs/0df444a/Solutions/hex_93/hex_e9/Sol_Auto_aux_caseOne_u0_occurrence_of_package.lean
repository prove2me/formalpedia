-- Prove2me | solution 1 for Auto.aux_caseOne_u0_occurrence_of_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:44.927611+00:00
-- url     : https://prove2.me/submissions/b78c8b31-e464-4c28-94f2-37dc301c86e8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_01.hex_1b.Thm_Auto_aux_caseOne_distanceBall_scale_ratio_le
public import Theorems.hex_5a.hex_c3.Thm_Auto_aux_caseOne_u0_occurrence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (_hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 0)
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) (w0 w1 : ℝ) :
    (∫ p : ℝ, min 1 (lambda⁻¹ * |p|) *
      (scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p)) *
      scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
      scaledBracketBump 2 (q.1 1 j) (w1 - p)) ≤
      16 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm
              (fun k => (2 : ℝ) ^ ι.1.1 *
                γ.scales i 1 (k + (geometricDelta γ : ℤ))) q j
              (w0 - w1, w0 + w1) r := by
  let lamSeq : ℤ → ℝ := fun k => (2 : ℝ) ^ ι.1.1 *
    γ.scales i 1 (k + (geometricDelta γ : ℤ))
  have hlam : SpacedSequence lamSeq := by
    intro k
    refine ⟨?_, ?_⟩
    · dsimp [lamSeq]
      exact mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 _).1
    · dsimp [lamSeq]
      calc
        2 * ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (k + (geometricDelta γ : ℤ))) =
            (2 : ℝ) ^ ι.1.1 *
              (2 * γ.scales i 1 (k + (geometricDelta γ : ℤ))) := by ring
        _ ≤ (2 : ℝ) ^ ι.1.1 *
              γ.scales i 1 ((k + (geometricDelta γ : ℤ)) + 1) :=
            mul_le_mul_of_nonneg_left
              (γ.scales_spaced i 1 (k + (geometricDelta γ : ℤ))).2 (by positivity)
        _ = (2 : ℝ) ^ ι.1.1 *
              γ.scales i 1 ((k + 1) + (geometricDelta γ : ℤ)) := by
            congr 1
            ring_nf
  rcases hP.1 q hqmem with ⟨hqball0, hqball1⟩
  have hq : ∀ s : Fin 2, SpacedSequence (q.1 s) := by
    intro s
    fin_cases s
    · exact hqball0.1
    · exact hqball1.1
  have hpow : (2 : ℝ) ^ (-ι.1.1) =
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
    have hnat : (ι.1.1.natAbs : ℤ) = ι.1.1 :=
      Int.natAbs_of_nonneg hpositive.le
    have hnatR : ((ι.1.1.natAbs : ℕ) : ℝ) = (ι.1.1 : ℝ) := by
      calc
        ((ι.1.1.natAbs : ℕ) : ℝ) = ((ι.1.1.natAbs : ℤ) : ℝ) := by norm_num
        _ = (ι.1.1 : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hnat
    calc
      (2 : ℝ) ^ (-ι.1.1) = Real.rpow 2 ((-ι.1.1 : ℤ) : ℝ) :=
        (Real.rpow_intCast _ _).symm
      _ = Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
        congr 1
        rw [Int.cast_neg, ← hnatR]
  have hratio0 := aux_caseOne_distanceBall_scale_ratio_le
    (γ.scales_spaced i 1) hqball0 ι.1.1 j
  have hratio1 := aux_caseOne_distanceBall_scale_ratio_le
    (γ.scales_spaced i 1) hqball1 ι.1.1 j
  have hscale0 : q.1 0 j / lamSeq j ≤
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
    change q.1 0 j / ((2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) ≤ _
    exact hratio0.trans_eq hpow
  have hscale1 : q.1 1 j / lamSeq j ≤
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
    change q.1 1 j / ((2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) ≤ _
    exact hratio1.trans_eq hpow
  have hmain := aux_caseOne_u0_occurrence (ι.1.1.natAbs) lamSeq hlam q hq j w0 w1
    hqu hscale0 hscale1
  have hExponent : -(((ι.1.1.natAbs : ℕ) : ℝ) / 2) =
      -((ι.1.1.natAbs : ℕ) : ℝ) / 2 := by ring
  rw [hExponent] at hmain
  simpa [lamSeq, hlambda] using hmain
end Auto
