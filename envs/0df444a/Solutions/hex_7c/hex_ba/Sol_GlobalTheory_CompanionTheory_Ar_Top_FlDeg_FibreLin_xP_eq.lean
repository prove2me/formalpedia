-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:25.025665+00:00
-- url     : https://prove2.me/submissions/5f487ca2-e744-441c-b501-17fb25f0a562

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations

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
theorem _root_.solution (j : K → FlBlock Ψ N) (p : Σ k, PIdx j k) :
    xP j p = algebraMap (MvPolynomial K (ΩFl Ψ N)) (CF Ψ N K) (C (yPart j p) * X p.1) := by
  rw [map_mul, xP, tF, thF, RingHom.comp_apply, IsScalarTower.algebraMap_apply (ΩFl Ψ N)
    (MvPolynomial K (ΩFl Ψ N)) (CF Ψ N K), MvPolynomial.algebraMap_eq]
  rfl
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
