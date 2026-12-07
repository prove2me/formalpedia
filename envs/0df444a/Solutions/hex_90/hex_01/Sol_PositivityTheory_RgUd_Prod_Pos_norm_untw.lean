-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos.norm_untw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:18.439667+00:00
-- url     : https://prove2.me/submissions/d13edbee-7a69-4e1e-ad4e-0c9e345fee59

import Definitions.hex_97.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_PositiveProducts_NontrivialOfNeBot
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_32.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_PositiveProducts_PosProdOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Pos
theorem _root_.solution (X : ℝ) (hX0 : 0 < X) (y : ℝ) (c : ℂ) : ‖c * ((X ^ (-y) : ℝ) : ℂ)‖ * X ^ y = ‖c‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hX0 _), mul_assoc,
    ← Real.rpow_add hX0, neg_add_cancel, Real.rpow_zero, mul_one]
end PositivityTheory.RgUd.Prod.Pos
