-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.volume_ellS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:43:51.186622+00:00
-- url     : https://prove2.me/submissions/0cd9236c-fe4a-41bf-bbef-e277d839eb6d

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_2b.hex_cf.Thm_ReciprocityTheory_GeometryOfNumbersTheory_measurePreserving_psi
import Theorems.hex_40.hex_3e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellS_eq
import Theorems.hex_32.hex_3d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellT_props

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} {v : Fin r → V} (hli : LinearIndependent K v)
    (R : ℝ) : (volume (ellS h v R)).toReal =
      (∏ w, (volume {u : Fin r → ℝ | qR (gramR h v w) u ≤ R ^ 2}).toReal) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (volume {u : Fin r → ℂ | qC (h.gram w.1.embedding v) u ≤ R ^ 2}).toReal := by
  rw [show ellS h v R = psi K r ⁻¹' ellT h v R from ellS_eq h v R,
    (measurePreserving_psi r).measure_preimage (ellT_props h hli R).2.2.nullMeasurableSet, ellT,
    Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
  all_goals rfl
end ReciprocityTheory.GeometryOfNumbersTheory
