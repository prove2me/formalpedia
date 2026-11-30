-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:04.940134+00:00
-- url     : https://prove2.me/submissions/522f2710-3877-4f17-b27c-4a0f5804a8f5

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_e6.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_minorPolynomial_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution (j : K → FlBlock Ψ N) (k₀ : K) (w : CF Ψ N K) (hw0 : w ≠ 0)
    (hB : ∀ B : Fin (j k₀).2 → Fin N, StrictMono B →
      thF Ψ N K (minorPolynomial Ψ N (j k₀).1 (j k₀).2 (by have := (j k₀).2.2; omega) B) * w ∈ PhiF j k₀)
    (A : PIdx j k₀) : xP j ⟨k₀, A⟩ ∈ Submodule.span (PhiF j k₀) (Set.range (uF j k₀ w)) := by
  simp only [xP]
  rw [minorPolynomial_succ, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hm := hB (fun a => A.1 (b.succAbove a)) (A.2.comp (Fin.strictMono_succAbove b))
  have hs : ((-1 : CF Ψ N K) ^ (((j k₀).2 : ℕ) + (b : ℕ))) ∈ PhiF j k₀ := pow_mem (neg_mem (one_mem _)) _
  have e : thF Ψ N K ((-1) ^ (((j k₀).2 : ℕ) + (b : ℕ)) * X ((j k₀).1, ⟨(j k₀).2, step_le _⟩, A.1 b) *
        minorPolynomial Ψ N (j k₀).1 (j k₀).2 (by have := (j k₀).2.2; omega) (fun a => A.1 (b.succAbove a))) * tF Ψ N k₀ =
      (⟨_, mul_mem hs hm⟩ : PhiF j k₀) • uF j k₀ w (A.1 b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    simp only [map_mul, map_pow, map_neg, map_one, uF, rowF]
    field_simp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
