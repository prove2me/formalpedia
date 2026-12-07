-- Prove2me | solution 2 for HsVirial.hardSpherePairCoordinate_block_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:31.705913+00:00
-- url     : https://prove2.me/submissions/170e8a3a-a719-48b1-b0ab-f1ca579e002c

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (1, a)) = p.2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
