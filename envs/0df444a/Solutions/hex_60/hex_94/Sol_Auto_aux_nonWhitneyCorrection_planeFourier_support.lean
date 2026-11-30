-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrection_planeFourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:12:44.225241+00:00
-- url     : https://prove2.me/submissions/7b5b1ed3-f7b1-42ed-b61d-bd9c1ea750f4

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_54.hex_f8.Thm_Auto_fourierTransformWindow
public import Theorems.hex_c0.hex_36.Thm_Auto_aux_nonWhitneyCorrection_planeFourier_formula
public import Theorems.hex_18.hex_d0.Thm_Auto_aux_windowRescale_fourier_zero_of_inv_lt_abs
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) :
    Function.support (aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j)) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ 2 * (a (j - 1))⁻¹} := by
  intro z hz
  have hneq : aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j) z ≠ 0 :=
    Function.mem_support.mp hz
  have hs : 0 < a (j - 1) := aux_spacedSequence_pos ha _
  have ht : 0 < a j := aux_spacedSequence_pos ha _
  have hscale : 2 * a (j - 1) ≤ a j := by
    convert (ha (j - 1)).2 using 1; ring_nf
  have hle : a (j - 1) ≤ a j := by linarith
  have hinv : (a j)⁻¹ ≤ (a (j - 1))⁻¹ := (inv_le_inv₀ ht hs).2 hle
  let f : ℝ → ℝ := fun x => aux_windowRescale phi0 (a (j - 1)) x -
    aux_windowRescale phi1 (a j) x
  let g : ℝ → ℝ := aux_windowRescale phi0 (a j)
  let h : ℝ → ℝ := aux_windowRescale phi0 (a (j - 1))
  have hformula : aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j) z =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
        FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1) +
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (z 0) *
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (z 1) -
      FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (z 0) *
        FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (z 1) := by
    simpa [f, g, h] using
      aux_nonWhitneyCorrection_planeFourier_formula a ha phi0 phi1 j z
  have hkill (q : Fin 2) (hq : (a (j - 1))⁻¹ < |z q|) :
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z q) = 0 ∧
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (z q) = 0 ∧
          FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (z q) = 0 := by
    have hold : FourierTransform.fourier (fun x : ℝ =>
        (aux_windowRescale phi0 (a (j - 1)) x : ℂ)) (z q) = 0 :=
      aux_windowRescale_fourier_zero_of_inv_lt_abs phi0 hpair.1 hs (z q) hq
    have hcurrent : FourierTransform.fourier (fun x : ℝ =>
        (aux_windowRescale phi0 (a j) x : ℂ)) (z q) = 0 :=
      aux_windowRescale_fourier_zero_of_inv_lt_abs phi0 hpair.1 ht (z q)
        (lt_of_le_of_lt hinv hq)
    have hwindowSq := fourierTransformWindow a ha phi0 phi1 hpair j (z q)
    have hdiff : FourierTransform.fourier (fun x : ℝ =>
        (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ))
        (z q) = 0 := by
      apply sq_eq_zero_iff.mp
      rw [hwindowSq, hold, hcurrent]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · change FourierTransform.fourier (fun x : ℝ =>
        ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ))
        (z q) = 0
      have hcast : (fun x : ℝ =>
          ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ)) =
          (fun x : ℝ =>
            (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ)) := by
        funext x
        push_cast
        rfl
      rw [hcast]
      exact hdiff
    · simpa [g] using hcurrent
    · simpa [h] using hold
  by_contra hstrip
  have hstrip' : 2 * (a (j - 1))⁻¹ < |z 0 + z 1| := lt_of_not_ge hstrip
  have hcoord : (a (j - 1))⁻¹ < |z 0| ∨ (a (j - 1))⁻¹ < |z 1| := by
    by_cases h0 : (a (j - 1))⁻¹ < |z 0|
    · exact Or.inl h0
    · right
      by_contra h1
      have h0le : |z 0| ≤ (a (j - 1))⁻¹ := le_of_not_gt h0
      have h1le : |z 1| ≤ (a (j - 1))⁻¹ := le_of_not_gt h1
      have hsum : |z 0 + z 1| ≤ 2 * (a (j - 1))⁻¹ := by
        calc
          |z 0 + z 1| ≤ |z 0| + |z 1| := abs_add_le _ _
          _ ≤ (a (j - 1))⁻¹ + (a (j - 1))⁻¹ := add_le_add h0le h1le
          _ = 2 * (a (j - 1))⁻¹ := by ring
      exact (not_lt_of_ge hsum) hstrip'
  rcases hcoord with h0 | h1
  · rcases hkill 0 h0 with ⟨hf, hg, hh⟩
    apply hneq
    rw [hformula]
    simp [hf, hg, hh]
  · rcases hkill 1 h1 with ⟨hf, hg, hh⟩
    apply hneq
    rw [hformula]
    simp [hf, hg, hh]
end Auto
