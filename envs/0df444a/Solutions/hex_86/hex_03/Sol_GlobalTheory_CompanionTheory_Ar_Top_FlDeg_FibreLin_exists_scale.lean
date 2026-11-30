-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:47.598704+00:00
-- url     : https://prove2.me/submissions/e3b06aaa-7bb0-48de-b9c5-045e19820fc7

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_1d.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_tF_mem_rest
import Theorems.hex_0b.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_xP_eq_minor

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
theorem _root_.solution (j : K → FlBlock Ψ N) (hj : IsChain j) (k₀ : K) (s : ℕ) (hs : s = (j k₀).2) (hsN : s ≤ N) :
    ∃ w : CF Ψ N K, w ≠ 0 ∧ w ∈ restF j k₀ ∧ ∀ B : Fin s → Fin N, StrictMono B →
      thF Ψ N K (minorPolynomial Ψ N (j k₀).1 s hsN B) * w ∈ PhiF j k₀ := by
  cases s with
  | zero =>
    refine ⟨1, one_ne_zero, one_mem _, fun B _ => ?_⟩
    simp only [minorPolynomial, Matrix.det_isEmpty, map_one, mul_one]
    exact one_mem _
  | succ s' =>
    have hlt := (j k₀).2.2
    obtain ⟨kp, hkp⟩ := hj.down k₀ ((j k₀).1, ⟨s', by omega⟩) rfl (by simp only; omega)
    have hne : kp ≠ k₀ := by
      rintro rfl
      have := congrArg (fun q : FlBlock Ψ N => (q.2 : ℕ)) hkp
      simp only at this
      omega
    refine ⟨tF Ψ N kp, (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _),
      tF_mem_rest j hne, fun B hB => ?_⟩
    obtain ⟨B', h⟩ := xP_eq_minor j kp (j k₀).1 (s' + 1) hsN (by rw [hkp]) (by rw [hkp]) B hB
    rw [← h]
    exact IntermediateField.subset_adjoin _ _ ⟨⟨⟨kp, hne⟩, B'⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
