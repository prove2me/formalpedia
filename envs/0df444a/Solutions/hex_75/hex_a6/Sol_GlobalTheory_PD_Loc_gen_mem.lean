-- Prove2me | solution 1 for GlobalTheory.PD.Loc.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:32.441484+00:00
-- url     : https://prove2.me/submissions/55055d54-4023-4381-9392-e517a6bfa51b

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_47.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Loc
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}
namespace GlobalTheory.PD.Loc
theorem _root_.solution (I : Finset (Fin (d + 1))) {i : Fin (d + 1)} (hi : i ∈ I) (j : Fin (d + 1)) :
    x j / x i ∈ rA k x I :=
  Algebra.subset_adjoin ⟨i, hi, j, rfl⟩
end GlobalTheory.PD.Loc
