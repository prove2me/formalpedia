-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScXuExists.BrB.first_projection_split_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:19.72176+00:00
-- url     : https://prove2.me/submissions/647b36d4-7204-4d67-b3b1-945a89a3ec0d

import Mathlib
import Definitions.hex_82.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_SplitGL
import Definitions.hex_24.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_SecondProjectionSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists PI.UnitaryGroupMassFormula.ScXuExists.BrB
open Matrix PI.UnitaryGroupMassFormula.AdIndexEq
theorem solution {K R : Type} [Field K] [CommRing R] (σ : R →+* R) (p1 : R →+* K)
    (hb : Function.Bijective (piHom σ p1)) (r : R) : SplitGL.p1 (piEquiv σ p1 hb) r = p1 r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
