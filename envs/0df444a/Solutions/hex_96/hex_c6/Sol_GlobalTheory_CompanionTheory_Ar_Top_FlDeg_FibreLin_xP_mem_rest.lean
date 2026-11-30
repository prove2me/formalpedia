-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_mem_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:43.960133+00:00
-- url     : https://prove2.me/submissions/4246944c-5769-4e07-9a28-f0034ade5a9a

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_1d.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_tF_mem_rest
import Theorems.hex_02.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_det_mem
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
theorem _root_.solution (j : K → FlBlock Ψ N) (hj : IsChain j) {k₀ : K} (htop : ∀ k, ((j k).2 : ℕ) ≤ (j k₀).2)
    {k : K} (hk : k ≠ k₀) (A : PIdx j k) : xP j ⟨k, A⟩ ∈ restF j k₀ := by
  refine mul_mem (det_mem _ _ _ fun a b => ?_) (tF_mem_rest j hk)
  refine IntermediateField.subset_adjoin _ _ ⟨Sum.inr _, ?_, rfl⟩
  rintro ⟨(_ | c), h⟩
  · simp [specF] at h
  · simp only [specF, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    have h3 : (a : ℕ) = (j k₀).2 := by
      have := congrArg Fin.val h2
      simpa [rowF] using this.symm
    have h4 : (a : ℕ) < (j k).2 + 1 := a.2
    have h5 := htop k
    exact hk (hj.inj (Prod.ext h1.symm (Fin.ext (by omega))))
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
