-- Prove2me | solution 1 for JensenOperatorInequality.convexOn_of_operatorConvexOn_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:55.953325+00:00
-- url     : https://prove2.me/submissions/65ed5677-19f4-4786-b6da-61f30258d858

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf : OperatorConvexOn (ℋ := ℋ) I f) :
    ConvexOn ℝ I f := by
  refine ⟨hI.convex, ?_⟩
  intro x hxI y hyI a b ha hb hab
  have hb1 : b ≤ 1 := by
    linarith
  have halg_combo (u v r s : ℝ) :
      u • (algebraMap ℝ (ℋ →L[ℂ] ℋ) r) + v • (algebraMap ℝ (ℋ →L[ℂ] ℋ) s) =
        algebraMap ℝ (ℋ →L[ℂ] ℋ) (u * r + v * s) := by
    calc
      u • (algebraMap ℝ (ℋ →L[ℂ] ℋ) r) + v • (algebraMap ℝ (ℋ →L[ℂ] ℋ) s) =
          (algebraMap ℝ (ℋ →L[ℂ] ℋ) u) * (algebraMap ℝ (ℋ →L[ℂ] ℋ) r) +
            (algebraMap ℝ (ℋ →L[ℂ] ℋ) v) * (algebraMap ℝ (ℋ →L[ℂ] ℋ) s) := by
              rw [Algebra.smul_def, Algebra.smul_def]
      _ = algebraMap ℝ (ℋ →L[ℂ] ℋ) (u * r) + algebraMap ℝ (ℋ →L[ℂ] ℋ) (v * s) := by
            simp
      _ = algebraMap ℝ (ℋ →L[ℂ] ℋ) (u * r + v * s) := by
            simp
  have hop :
      cfcR (ℋ := ℋ) f
          ((1 - b) • (algebraMap ℝ (ℋ →L[ℂ] ℋ) x) + b • (algebraMap ℝ ((ℋ →L[ℂ] ℋ)) y)) ≤
        (1 - b) • cfcR (ℋ := ℋ) f (algebraMap ℝ (ℋ →L[ℂ] ℋ) x) +
          b • cfcR (ℋ := ℋ) f (algebraMap ℝ (ℋ →L[ℂ] ℋ) y) :=
    hf (A := algebraMap ℝ (ℋ →L[ℂ] ℋ) x) (B := algebraMap ℝ (ℋ →L[ℂ] ℋ) y) (t
        := b)
      (cfc_predicate_algebraMap x) (cfc_predicate_algebraMap y) hb hb1
      ((CFC.spectrum_algebraMap_subset x).trans (Set.singleton_subset_iff.mpr hxI))
      ((CFC.spectrum_algebraMap_subset y).trans (Set.singleton_subset_iff.mpr hyI))
  have hx :
      cfcR (ℋ := ℋ) f (algebraMap ℝ (ℋ →L[ℂ] ℋ) x) = algebraMap ℝ ((ℋ →L[ℂ] ℋ)) (f x) := by
    simp [cfcR, LownerHeinzCore.cfcR]
  have hy :
      cfcR (ℋ := ℋ) f (algebraMap ℝ (ℋ →L[ℂ] ℋ) y) = algebraMap ℝ ((ℋ →L[ℂ] ℋ)) (f y) := by
    simp [cfcR, LownerHeinzCore.cfcR]
  have hxy :
      cfcR (ℋ := ℋ) f (algebraMap ℝ (ℋ →L[ℂ] ℋ) ((1 - b) * x + b * y)) =
        algebraMap ℝ (ℋ →L[ℂ] ℋ) (f ((1 - b) * x + b * y)) := by
    simpa [cfcR, LownerHeinzCore.cfcR] using
      cfc_algebraMap (A := (ℋ →L[ℂ] ℋ)) (((1 - b) * x + b * y)) f
  rw [halg_combo (u := 1 - b) (v := b) (r := x) (s := y), hxy, hx, hy,
    halg_combo (u := 1 - b) (v := b) (r := f x) (s := f y)] at hop
  have hscalar :
      algebraMap ℝ (ℋ →L[ℂ] ℋ) (f ((1 - b) * x + b * y)) ≤
        algebraMap ℝ (ℋ →L[ℂ] ℋ) ((1 - b) * f x + b * f y) := by
    simpa [Algebra.smul_def] using hop
  have hspec_le :
      ∀ z ∈ spectrum ℝ (algebraMap ℝ (ℋ →L[ℂ] ℋ) (f ((1 - b) * x + b * y))),
        z ≤ (1 - b) * f x + b * f y := by
    simpa using
      (le_algebraMap_iff_spectrum_le
        (R := ℝ) (A := (ℋ →L[ℂ] ℋ))
        (a := algebraMap ℝ (ℋ →L[ℂ] ℋ) (f ((1 - b) * x + b * y)))
        (r := (1 - b) * f x + b * f y)
        (ha := cfc_predicate_algebraMap (A := (ℋ →L[ℂ] ℋ)) (f ((1 - b) * x + b *
            y)))).1 hscalar
  have ha' : a = 1 - b := by
    linarith
  have hscalar' : f ((1 - b) * x + b * y) ≤ (1 - b) * f x + b * f y := by
    obtain ⟨z, hz⟩ :=
      ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ)
        (algebraMap ℝ (ℋ →L[ℂ] ℋ) (f ((1 - b) * x + b * y)))
        (cfc_predicate_algebraMap (A := (ℋ →L[ℂ] ℋ)) (f ((1 - b) * x + b * y)))
    have hz_eq : z = f ((1 - b) * x + b * y) := by
      have hz_single :=
        CFC.spectrum_algebraMap_subset (R := ℝ) (A := (ℋ →L[ℂ] ℋ)) (f ((1 - b) * x
            + b * y)) hz
      simpa using hz_single
    simpa [hz_eq] using hspec_le z hz
  simpa [smul_eq_mul, ha'] using hscalar'
end JensenOperatorInequality
