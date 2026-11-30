-- Prove2me | solution 1 for HsVirial.hardSpherePairCoordinate_block_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:28.223121+00:00
-- url     : https://prove2.me/submissions/b8cba234-88c9-472f-a8e0-0f222b0ddcea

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
namespace HsVirial
theorem _root_.solution (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (1, a)) = p.2 := by
  change (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => hardSpherePairCoordinateEquiv p (1, a)) =
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (fun a => p.2.ofLp a)
  congr 1
end HsVirial
