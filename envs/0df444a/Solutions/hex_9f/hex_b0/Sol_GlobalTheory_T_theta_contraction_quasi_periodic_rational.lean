-- Prove2me | solution 1 for GlobalTheory.T.theta_contraction_quasi_periodic_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:16:25.323479+00:00
-- url     : https://prove2.me/submissions/7ef44676-550b-4587-87cb-b445c6fd50ec

import Mathlib
import Definitions.hex_0e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionQuasiPeriodicRational
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOHZeroRight
import Definitions.hex_28.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionQuasiPeriodicRationalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_93.hex_5c.Thm_GlobalTheory_ContrComb_contr_quasi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ρ σ : ℕ) (B : BesLev D ρ) (B' : BesLev D σ) (l : Link B B'.L B'.ζ) (S : HSp D) (vL : VolM D B'.L.rank S.rank) (ψ : AddChar (AF D.host.F) ℂ) (f₁ : WO B.V₀ S → ℂ) (f₂ : WO S B'.V₀ → ℂ), IsThetaFunO ψ B.V₀ S f₁ → IsThetaFunO ψ S B'.V₀ f₂ → (∀ γ u v, contr l S vL f₁ f₂ (ratW S B.A γ + u) v = ψ (-(symplOH B.A S (ratW S B.A γ) u)) * contr l S vL f₁ f₂ u v) ∧ ∀ γ u v, contr l S vL f₁ f₂ u (ratW B'.A S γ + v) = ψ (-(symplOH S B'.A (ratW B'.A S γ) v)) * contr l S vL f₁ f₂ u v := by
  first | exact @GlobalTheory.ContrComb.contr_quasi | exact GlobalTheory.ContrComb.contr_quasi | (intros; apply GlobalTheory.ContrComb.contr_quasi <;> assumption)
end _root_.GlobalTheory.T
