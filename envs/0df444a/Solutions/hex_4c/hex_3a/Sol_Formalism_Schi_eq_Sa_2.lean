-- Prove2me | solution 2 for Formalism.Schi_eq_Sa
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:34:43.659291+00:00
-- url     : https://prove2.me/submissions/f5f16c2b-2c34-419e-8503-57538c8ed3d4

import Definitions.hex_1c.hex_a0.Def_Formalism_DefsOC
import Definitions.hex_42.hex_2a.Def_Formalism_ZetaNonvanishing_Assembly
import Definitions.hex_4f.hex_98.Def_Formalism_ZetaNonvanishing_MeasurableGchi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Formalism
open ArithmeticFunction
theorem solution {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Schi χ = Sa (fun n => Λ n * (χ n).re) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
