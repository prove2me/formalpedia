-- Prove2me | solution 1 for LownerHeinzCore.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:24.699743+00:00
-- url     : https://prove2.me/submissions/6a4b7d61-89c1-4f1c-a4f8-5a86865f63f5

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
import Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi
import Theorems.hex_07.hex_96.Thm_LownerHeinzCore_power_Icc_zero_one_operatorMonotoneOn_Ici

section
namespace LownerHeinzCore
universe u
open CFC
section Spectrum
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- The spectrum of `X ^ r` (via `cfc`) stays in `(0, ∞)` when the spectrum of `X` does. -/
private lemma spectrum_cfcR_rpow_subset_Ioi {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) (r : ℝ) :
    spectrum ℝ (cfcR (fun x : ℝ ↦ x ^ r) X) ⊆ Set.Ioi (0 : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ X) := fun x hx ↦
    (Real.continuousAt_rpow_const x r (Or.inl (Set.mem_Ioi.mp (Xs hx)).ne')).continuousWithinAt
  have hspec : spectrum ℝ (cfcR (fun x : ℝ ↦ x ^ r) X) = (fun x : ℝ ↦ x ^ r) '' spectrum ℝ X := by
    dsimp [cfcR]
    simpa using
      (cfc_map_spectrum (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (f := fun x : ℝ ↦ x ^ r)
        (a := X) (ha := hX) (hf := hcont))
  intro y hy
  rw [hspec] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using Real.rpow_pos_of_pos (Set.mem_Ioi.mp (Xs hx)) r
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Composing the functional calculi: `(X ^ r)⁻¹ = X ^ (-r)` for spectra in `(0, ∞)`. -/
private lemma cfcR_one_div_cfcR_rpow {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) (r : ℝ) :
    cfcR (fun x : ℝ ↦ 1 / x) (cfcR (fun x : ℝ ↦ x ^ r) X) = cfcR (fun x : ℝ ↦ x ^ (-r)) X := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ X) := fun x hx ↦
    (Real.continuousAt_rpow_const x r (Or.inl (Set.mem_Ioi.mp (Xs hx)).ne')).continuousWithinAt
  have hs : (fun x : ℝ ↦ x ^ r) '' spectrum ℝ X ⊆ ({0}ᶜ : Set ℝ) := by
    rintro y ⟨x, hx, rfl⟩
    simpa [Set.mem_compl_singleton_iff] using
      (Real.rpow_pos_of_pos (Set.mem_Ioi.mp (Xs hx)) r).ne'
  have hg : ContinuousOn (fun y : ℝ ↦ 1 / y) ((fun x : ℝ ↦ x ^ r) '' spectrum ℝ X) := by
    simpa [one_div] using (continuousOn_inv₀.mono hs)
  have hcomp :
      cfcR (fun y : ℝ ↦ 1 / y) (cfcR (fun x : ℝ ↦ x ^ r) X) =
        cfcR (fun x : ℝ ↦ 1 / (x ^ r)) X := by
    dsimp [cfcR]
    simpa [Function.comp] using
      (cfc_comp' (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (g := fun y : ℝ ↦ 1 / y)
        (f := fun x : ℝ ↦ x ^ r) (a := X) (hg := hg) (hf := hcont) (ha := hX)).symm
  rw [hcomp]
  dsimp [cfcR]
  apply cfc_congr
  intro x hx
  dsimp only
  simpa [one_div] using (Real.rpow_neg (Set.mem_Ioi.mp (Xs hx)).le r).symm
end Spectrum
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]
namespace LownerHeinzCore
theorem _root_.solution : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by
  intro p hp
  dsimp [OperatorMonotoneOn]
  intro A B hA_sa hB_sa hBA hspA hspB
  let q : ℝ := -p
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨neg_nonneg.mpr hp.2, by simpa [q] using neg_le_neg hp.1⟩
  have hBAq : cfcR (fun x : ℝ ↦ x ^ q) B ≤ cfcR (fun x : ℝ ↦ x ^ q) A :=
    power_Icc_zero_one_operatorMonotoneOn_Ici q hq (A := A) (B := B) hA_sa hB_sa hBA
      (hspA.trans Set.Ioi_subset_Ici_self) (hspB.trans Set.Ioi_subset_Ici_self)
  let Aq : 𝓐 := cfcR (fun x : ℝ ↦ x ^ q) A
  let Bq : 𝓐 := cfcR (fun x : ℝ ↦ x ^ q) B
  have hAq_sa : IsSelfAdjoint Aq := by
    dsimp [Aq, cfcR]
    exact cfc_predicate _ _
  have hBq_sa : IsSelfAdjoint Bq := by
    dsimp [Bq, cfcR]
    exact cfc_predicate _ _
  have h_inv : cfcR (fun x : ℝ ↦ 1 / x) Aq ≤ cfcR (fun x : ℝ ↦ 1 / x) Bq :=
    one_div_operatorAntitoneOn_Ioi hAq_sa hBq_sa hBAq
      (spectrum_cfcR_rpow_subset_Ioi hA_sa hspA q) (spectrum_cfcR_rpow_subset_Ioi hB_sa hspB q)
  rw [show cfcR (fun x : ℝ ↦ 1 / x) Aq = cfcR (fun x : ℝ ↦ x ^ p) A by
        simpa [Aq, q, neg_neg] using cfcR_one_div_cfcR_rpow hA_sa hspA q,
      show cfcR (fun x : ℝ ↦ 1 / x) Bq = cfcR (fun x : ℝ ↦ x ^ p) B by
        simpa [Bq, q, neg_neg] using cfcR_one_div_cfcR_rpow hB_sa hspB q] at h_inv
  simpa [cfcR, cfc_neg] using neg_le_neg h_inv
end LownerHeinzCore
