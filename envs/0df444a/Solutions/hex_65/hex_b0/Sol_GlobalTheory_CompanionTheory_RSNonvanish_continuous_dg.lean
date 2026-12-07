-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSNonvanish.continuous_dg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:05:02.24384+00:00
-- url     : https://prove2.me/submissions/26bd1c76-f19a-42fa-91ab-0880c3bf62b6

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution : Continuous (fun a : Fˣ => (dg2 a 1 : GL (Fin 2) F)) := by 
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [dg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Units.val_one]
    · exact Units.continuous_val
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  · fin_cases i <;> fin_cases j <;>
      simp only [dg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Units.val_one, inv_one]
    · exact Units.continuous_val.comp (continuous_inv (G := Fˣ))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
