-- Prove2me | solution 1 for SeveralComplexVariables.partialDeriv_partialDeriv_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:50.430867+00:00
-- url     : https://prove2.me/submissions/8f715253-3d23-4995-8774-bebd780ad2a8

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_04.hex_4a.Thm_SeveralComplexVariables_hasFDerivAt_partialDeriv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {z : ι → ℂ} (hz : z ∈ U) (i j : ι) :
    partialDeriv i (partialDeriv j f) z = partialDeriv j (partialDeriv i f) z := by
  rw [partialDeriv_eq_fderiv (hasFDerivAt_partialDeriv hf hU hz j).differentiableAt,
    partialDeriv_eq_fderiv (hasFDerivAt_partialDeriv hf hU hz i).differentiableAt,
    (hasFDerivAt_partialDeriv hf hU hz j).fderiv,
    (hasFDerivAt_partialDeriv hf hU hz i).fderiv]
  exact (hf z hz).contDiffAt.isSymmSndFDerivAt_of_omega (Pi.single i 1) (Pi.single j 1)
end SeveralComplexVariables
