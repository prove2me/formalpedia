-- Prove2me | solution 1 for GlobalTheory.LawDer.MonoIter.iterate_order
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:37.545065+00:00
-- url     : https://prove2.me/submissions/db62631c-9048-4c26-bed7-a4d4b640b32c

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Theorems.hex_4d.hex_c8.Thm_GlobalTheory_T_invariantDerivation_coeff_eq_zero_of_degree_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ i, constantCoeff (μ i) = 0) (u : Fin d → R) :
    ∀ (k m : ℕ) (F : MvPowerSeries (Fin d) R), (∀ β : Fin d →₀ ℕ, β.degree < m + k → coeff β F = 0) →
      ∀ β : Fin d →₀ ℕ, β.degree < m → coeff β ((invDer μ u)^[k] F) = 0 := by
  intro k
  induction k with
  | zero => intro m F h β hβ; exact h β (by simpa using hβ)
  | succ k ih =>
    intro m F h β hβ
    rw [Function.iterate_succ_apply]
    refine ih m _ (fun γ hγ => GlobalTheory.T.invariantDerivation_coeff_eq_zero_of_degree_lt R d μ hc u F (m + k) ?_ γ hγ) β hβ
    intro δ hδ
    exact h δ (by omega)
