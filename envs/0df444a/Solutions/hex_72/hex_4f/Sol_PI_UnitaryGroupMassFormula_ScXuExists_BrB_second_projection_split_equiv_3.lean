-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.ScXuExists.BrB.second_projection_split_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:05.790765+00:00
-- url     : https://prove2.me/submissions/a863be50-bfed-4818-9272-492cf4f54f2e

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
    (hb : Function.Bijective (piHom σ p1)) (r : R) : SplitGL.p2 (piEquiv σ p1 hb) r = p1 (σ r) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold SplitGL.p2; try unfold piEquiv; first | rfl | ring | abel | norm_num | simp_all | grind)
