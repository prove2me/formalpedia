-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.fibre_parseval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:42.227531+00:00
-- url     : https://prove2.me/submissions/8d6c9e49-ba8b-4646-b6b0-9223275c4aef

import Definitions.hex_e8.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModePointwiseBound
import Definitions.hex_cf.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
import Theorems.hex_48.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_fib_continuous
import Theorems.hex_9f.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_fib_periodic
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_84.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torus_parseval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    (v : Vsp X.dim) :
    HasSum (fun n => ‖zmC hI s n v‖ ^ 2)
      (∫ t in zmBox (Module.finrank ℝ (IR I)), ‖zmG I s (v + tb hI t)‖ ^ 2) :=
  tof_torus_parseval (fun t => zmG I s (v + tb hI t)) (fib_continuous hI hs v)
    (fun t n => fib_periodic hI hs v t n)
end ReciprocityTheory.ChartRestriction.G.I2.ZM
