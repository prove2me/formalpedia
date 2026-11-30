-- Prove2me | solution 1 for GlobalTheory.Mean4.shapeF_of_shapeC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:20.608014+00:00
-- url     : https://prove2.me/submissions/4c9df794-9823-48f6-b3cf-6591f2ebcdb2

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_95.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBoundedStatement
import Definitions.hex_e1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChange
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_Mean4_tendsto_zero_of_monomials
import Theorems.hex_46.hex_a0.Thm_GlobalTheory_Mean4_tendsto_log_div_nat
import Theorems.hex_29.hex_2c.Thm_GlobalTheory_T_error_functional_coefficient_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y),
    ShapeC Φ hh → ShapeF Φ hh := by
  intro D Y Φ hh ⟨C, B₁, H⟩
  have key : ∀ B : ℕ, ∃ (a b : ℝ) (EE : Fn Y), B₁ ≤ B →
      (∀ m : (D.what₂.Tau × Fin Y.N) →₀ ℕ, m.degree = dimY Y + 1 → |EE (monomial m 1)| ≤ C * Real.log B / B) ∧
      ∀ F, Φ B F - Y.vol * (hh F - a * shAll Y F - b * totAll Y F) = EE F := by
    intro B
    by_cases hB : B₁ ≤ B
    · obtain ⟨al, be, E, -, hE, hΦ⟩ := H B hB
      obtain ⟨EE, h1, h2⟩ := GlobalTheory.T.error_functional_coefficient_bounded D.what₂.Tau Y.N Y.j (Φ B) hh Y.vol (C * Real.log B / B)
        (fun _ => al) (fun _ => be) E hE hΦ
      refine ⟨al - be, be, EE, fun _ => ⟨h1, fun F => ?_⟩⟩
      rw [h2 F, shAll, totAll, Finset.mul_sum, Finset.mul_sum]
      ring
    · exact ⟨0, 0, 0, fun h => absurd h hB⟩
  choose a b EE hEE using key
  refine ⟨a, b, fun F hF => ?_⟩
  have h0 := tendsto_zero_of_monomials (dimY Y + 1) EE (fun m hm => ?_) F hF
  · refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop B₁] with B hB
    exact ((hEE B hB).2 F).symm
  · refine squeeze_zero_norm' ?_ (tendsto_log_div_nat C)
    filter_upwards [eventually_ge_atTop B₁] with B hB
    exact (hEE B hB).1 m hm
end GlobalTheory.Mean4
