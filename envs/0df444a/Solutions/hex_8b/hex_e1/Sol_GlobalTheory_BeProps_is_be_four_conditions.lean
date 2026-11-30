-- Prove2me | solution 1 for GlobalTheory.BeProps.is_be_four_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:53:01.734536+00:00
-- url     : https://prove2.me/submissions/5d680789-10ac-46b8-a6db-46e51e99b82c

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_0b.hex_f3.Thm_GlobalTheory_BeProps_b1
import Theorems.hex_2e.hex_c9.Thm_GlobalTheory_BeProps_b2
import Theorems.hex_91.hex_fb.Thm_GlobalTheory_BeProps_b3
import Theorems.hex_a5.hex_53.Thm_GlobalTheory_BeProps_b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BeProps
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d], Even d → ∀ be : MvPowerSeries (ZMod d) ℂ_[l],
    GlobalTheory.ThStr.IsBe d be → product_zeroth_first_parts.B1 l d be ∧ product_zeroth_first_parts.B2 l d be ∧ product_zeroth_first_parts.B3 l d be ∧ product_zeroth_first_parts.B4 l d be :=
  fun _ _ _ _ _ be h => ⟨b1 h, b2 h, b3 h, b4 h⟩
end GlobalTheory.BeProps
