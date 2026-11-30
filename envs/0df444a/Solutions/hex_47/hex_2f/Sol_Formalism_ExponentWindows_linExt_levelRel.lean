-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_levelRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:48:41.568561+00:00
-- url     : https://prove2.me/submissions/02752b96-3c4a-4603-b8b2-b77b4f525412

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_e3.hex_60.Thm_Formalism_ExponentWindows_linExt_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (g : (Fin r → O) →ₗ[O] O) (ϖ : O) (N k : ℕ) (y : Fin r → PowerSeries O)
    (L : PowerSeries O) (d : Fin r → O) :
    linExt g (C (ϖ ^ N) • (C (ϖ ^ k) • y - L • cst d)) =
      C (ϖ ^ N) * (C (ϖ ^ k) * linExt g y - L * C (g d)) := by
  rw [map_smul, map_sub, map_smul, map_smul, linExt_cst]
  simp only [smul_eq_mul]
end Formalism.ExponentWindows
