-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepAbovePlace_order_stepReciprocalRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:04:19.643024+00:00
-- url     : https://prove2.me/submissions/50a39148-7140-4af2-adcc-67eb238f888d

import Definitions.hex_d7.hex_e6.Def_QEC_Coding_AlgebraicGeometry_Towers_Step
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.GoingUp
import Definitions.hex_b0.hex_72.Def_QEC_Coding_AlgebraicGeometry_Towers_PlaceStep
import Theorems.hex_a2.hex_ec.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepIntegralRoot_ne_zero
import Theorems.hex_a2.hex_88.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepIntegralRoot_multiplicity
import Theorems.hex_95.hex_20.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepAbovePlace_order_integral_eq_multiplicity

set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution
    (P : GlobalPlace F256 K) (x : K) (hx : P.order x = -1) :
    (stepAbovePlace P x hx).order (stepReciprocalRoot P x hx) = 1 := by
  change (stepAbovePlace P x hx).order
    (algebraMap (StepIntegralClosure P x hx) (StepField P x hx)
      (stepIntegralRoot P x hx)) = 1
  rw [stepAbovePlace_order_integral_eq_multiplicity P x hx
      (stepIntegralRoot_ne_zero P x hx),
    stepIntegralRoot_multiplicity]
  norm_num
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
