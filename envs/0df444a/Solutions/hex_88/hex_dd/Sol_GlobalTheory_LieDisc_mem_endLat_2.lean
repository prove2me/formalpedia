-- Prove2me | solution 2 for GlobalTheory.LieDisc.mem_endLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:32.046486+00:00
-- url     : https://prove2.me/submissions/55fee548-ef00-455c-9390-a7ad8b1b29c2

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution {Λ : Submodule (𝓞 E) (Fin r → E)} {Y : Matrix (Fin r) (Fin r) E} :
    Y ∈ endLat Λ ↔ ∀ x ∈ Λ, Y *ᵥ x ∈ Λ := by 
  exact Iff.rfl
