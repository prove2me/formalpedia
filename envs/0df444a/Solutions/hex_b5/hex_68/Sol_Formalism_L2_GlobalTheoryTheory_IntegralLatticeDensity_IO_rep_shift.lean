-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.rep_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:21:43.756145+00:00
-- url     : https://prove2.me/submissions/d5c43817-50f7-4dc1-bdc3-061e20014645

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_27.hex_82.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SquareEqDiagOfQuadraticEven
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Theorems.hex_8d.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_two_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} (hS : SemiChar T La₂)
    {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁) {x y : VC D N N'} (hx : x ∈ La₂)
    (hy₁ : y ∈ La₁) (hy₂ : y ∈ La₂) (z : VC D N N') :
    al D T (x + y) * U D T (x + y) G z = al D T x * U D T x G z := by
  rw [two_step T hG hy₁ x z, hS x hx y hy₂]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
