-- Prove2me | solution 1 for GlobalTheory.RunNuTest.weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:04:23.837156+00:00
-- url     : https://prove2.me/submissions/73ff048b-db2c-48be-99fc-338aafe0d71b

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Theorems.hex_86.hex_d0.Thm_GlobalTheory_RunNuTest_isF
import Theorems.hex_c8.hex_29.Thm_GlobalTheory_RunNuTest_isL
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_RunNuTest_dim_eq
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_e8.hex_89.Thm_GlobalTheory_RunCounterexample_clauses_at_shifted_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunNuTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons NumberField IsDedekindDomain
variable {D : D7} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.RunNuTest
theorem _root_.solution (T : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    (kaR T hK j).n = D.R.nV ∧ D.R.nV = T.nP + T.TO * T.nWn ∧ WeightAlgebra.IsL D (kaR T hK j) (lR T hK j) T.TO T.nWn ∧
      WeightAlgebra.IsF' (kaR T hK j) (lR T hK j) (fR T hK j) T.TO T.nP ∧
      T.nWn = D.R.r + (T.nWn - D.R.r) ∧ D.R.r ≤ T.nWn - D.R.r ∧
      (∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 → 2 * T.TO ^ 2 ≤ (kaR T hK j).aP τ i) ∧
      (∀ τ (i : Fin (D.R.sigW j).2), i.1 + 1 = (D.R.sigW j).2 → 2 * T.TO ^ 2 ≤ (kaR T hK j).aM τ i) := by
  obtain ⟨a, b, c⟩ := GlobalTheory.RunCounterexample.clauses_at_shifted_gap T hK h1 h2
  have hP : ∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 → 2 * T.TO ^ 2 ≤ (kaR T hK j).aP τ i := by
    intro τ i hi
    have := b τ i hi
    have : (2 * (T.TO : ℝ) ^ 2) ≤ ((kaR T hK j).aP τ i : ℝ) := by linarith
    exact_mod_cast this
  have hw := T.nW_lo.2.1
  refine ⟨kaWt_n _ _ _ _, T.split, isL _ _ _ _ fun τ i hi => ?_, isF _ _ _ _ _ _, by omega, by omega, hP, fun τ i hi => ?_⟩
  · have := hP τ i (by have := i.2; omega)
    have h3 := T.TO_nW
    rw [dim_eq T h1 h2]
    nlinarith
  · have := c τ i hi
    have : (2 * (T.TO : ℝ) ^ 2) ≤ ((kaR T hK j).aM τ i : ℝ) := by linarith
    exact_mod_cast this
end GlobalTheory.RunNuTest
