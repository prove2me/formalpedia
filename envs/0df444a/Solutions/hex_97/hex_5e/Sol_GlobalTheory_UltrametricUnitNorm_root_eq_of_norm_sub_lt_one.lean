-- Prove2me | solution 1 for GlobalTheory.UltrametricUnitNorm.root_eq_of_norm_sub_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:32:24.65325+00:00
-- url     : https://prove2.me/submissions/9a7b5268-bf35-4c9b-8406-3d4d70631c80

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne
import Theorems.hex_3a.hex_ce.Thm_GlobalTheory_UltrametricUnitNorm_eq_of_norm_sub_lt
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_UltrametricUnitNorm_norm_natCast_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm
namespace GlobalTheory.UltrametricUnitNorm
theorem _root_.solution {l : ℕ} [hl : Fact (Nat.Prime l)] {m : ℕ} (hm : 0 < m) (hlm : ¬l ∣ m)
    {ζ η : Formalism.BasicNotions.Loc.Om l} (hζ : ζ ^ m = 1) (hη : η ^ m = 1) (h : ‖η - ζ‖ < 1) : η = ζ :=
  eq_of_norm_sub_lt hm (norm_natCast_eq_one hlm) hζ hη h
end GlobalTheory.UltrametricUnitNorm
