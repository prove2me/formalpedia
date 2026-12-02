-- Prove2me | solution 1 for HansenPedersen.cfcR_star_mul_self_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:47.655421+00:00
-- url     : https://prove2.me/submissions/883593cb-6b6f-4e8e-b8fc-c791de5d2464

import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Theorems.hex_2b.hex_13.Thm_HansenPedersen_cfcR_diagMapCLM_union
import Theorems.hex_bc.hex_92.Thm_HansenPedersen_Internal_diagMapCLM_mul_offDiagCLM
import Theorems.hex_cd.hex_95.Thm_HansenPedersen_Internal_offDiagCLM_inj
import Theorems.hex_03.hex_85.Thm_HansenPedersen_Internal_offDiagCLM_mul_diagMapCLM
import Theorems.hex_f1.hex_ed.Thm_HansenPedersen_Internal_offDiagCLM_mul_offDiagCLM
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono

section
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
section NormalCFC516
open Internal
omit [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] in
private theorem spectrum_star_mul_self_subset_Icc_norm_sq (A : L ℋ) :
    spectrum ℝ ((star A) * A) ⊆ Set.Icc (0 : ℝ) (‖A‖ ^ 2) := by
  intro x hx
  constructor
  · exact spectrum_star_mul_self_nonneg x hx
  · have hxnorm := spectrum.norm_le_norm_of_mem hx
    have hxnonneg : 0 ≤ x := spectrum_star_mul_self_nonneg x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hxnonneg, CStarRing.norm_star_mul_self, pow_two] using
      hxnorm
omit [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] in
private theorem spectrum_mul_star_self_subset_Icc_norm_sq (A : L ℋ) :
    spectrum ℝ (A * star A) ⊆ Set.Icc (0 : ℝ) (‖A‖ ^ 2) := by
  intro x hx
  have hx' : x ∈ spectrum ℝ (star (star A) * star A) := by
    simpa [star_star] using hx
  constructor
  · have : 0 ≤ x := by
      exact spectrum_star_mul_self_nonneg (b := star A) x hx'
    exact this
  · have hxnorm := spectrum.norm_le_norm_of_mem hx
    have hxnonneg : 0 ≤ x := by
      exact spectrum_star_mul_self_nonneg (b := star A) x hx'
    have hbound : x ≤ ‖A * star A‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hxnonneg] using hxnorm
    calc
      x ≤ ‖A * star A‖ := hbound
      _ = ‖A‖ * ‖A‖ := by
        simpa [star_star, norm_star] using (CStarRing.norm_star_mul_self (x := star A))
      _ = ‖A‖ ^ 2 := by rw [pow_two]
end NormalCFC516
end HansenPedersen
end

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open Internal
namespace HansenPedersen
theorem _root_.solution :
    ∀ {A : L ℋ} {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc (0 : ℝ) (‖A‖ ^ 2)) →
      A * cfcR (ℋ := ℋ) f ((star A) * A) = cfcR (ℋ := ℋ) f (A * star A) * A := by
  intro A f hf
  let T : (WithLp 2 (ℋ × ℋ)) →L[ℂ] (WithLp 2 (ℋ × ℋ)) :=
    Internal.offDiagCLM (star A) A
  have hσ₁ : spectrum ℝ ((star A) * A) ⊆ Set.Icc (0 : ℝ) (‖A‖ ^ 2) :=
    spectrum_star_mul_self_subset_Icc_norm_sq A
  have hσ₂ : spectrum ℝ (A * star A) ⊆ Set.Icc (0 : ℝ) (‖A‖ ^ 2) :=
    spectrum_mul_star_self_subset_Icc_norm_sq A
  have hσdiag :
      spectrum ℝ ((star A) * A) ∪ spectrum ℝ (A * star A) ⊆
        Set.Icc (0 : ℝ) (‖A‖ ^ 2) := by
    intro x hx
    rcases hx with hx | hx
    · exact hσ₁ hx
    · exact hσ₂ hx
  have hT2 : T ^ 2 =
      HansenPedersen.Internal.diagMapCLM ((star A) * A) (A * star A) := by
    simpa [T, pow_two] using
      Internal.offDiagCLM_mul_offDiagCLM (star A) A (star A) A
  have hdiag :
      cfc (R := ℝ) f (T ^ 2) =
        HansenPedersen.Internal.diagMapCLM
          (cfc (R := ℝ) f ((star A) * A)) (cfc (R := ℝ) f (A * star A)) := by
    rw [hT2]
    exact cfcR_diagMapCLM_union (f := f) (hf := hf.mono hσdiag)
      (ha := IsSelfAdjoint.star_mul_self A) (hb := IsSelfAdjoint.mul_star_self A)
  have hT2T : Commute (T ^ 2) T := (Commute.refl T).pow_left 2
  have hcomm : Commute (cfc (R := ℝ) f (T ^ 2)) T := hT2T.cfc_real f
  have hEq :
      cfc (R := ℝ) f (T ^ 2) * T = T * cfc (R := ℝ) f (T ^ 2) := hcomm.eq
  have hOff :
      Internal.offDiagCLM
          (cfc (R := ℝ) f ((star A) * A) * star A)
          (cfc (R := ℝ) f (A * star A) * A) =
        Internal.offDiagCLM
          (star A * cfc (R := ℝ) f (A * star A))
          (A * cfc (R := ℝ) f ((star A) * A)) := by
    simpa [T, hdiag, Internal.diagMapCLM_mul_offDiagCLM,
      Internal.offDiagCLM_mul_diagMapCLM] using hEq
  rcases Internal.offDiagCLM_inj hOff with ⟨hfst, hsnd⟩
  simpa [cfcR] using hsnd.symm
end HansenPedersen
