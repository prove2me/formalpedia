-- Prove2me | solution 1 for GlobalTheory.BeProps.b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:28.67422+00:00
-- url     : https://prove2.me/submissions/8cf6a575-73b7-45e5-8042-3b988205be6c

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_03.hex_fb.Thm_GlobalTheory_BeProps_parDeg_true_eq
import Theorems.hex_5a.hex_cf.Thm_GlobalTheory_BeProps_parDeg_false_eq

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
theorem _root_.solution {be : MvPowerSeries (ZMod d) ℂ_[l]} (h : IsBe d be) : product_zeroth_first_parts.B3 l d be := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := h.bideg m hm
  rw [parDeg_true_eq] at h1 h3
  rw [parDeg_false_eq] at h2 h3
  refine ⟨h1, h2, fun he => h3 ?_⟩
  rw [he]
  exact ⟨rfl, rfl⟩
end GlobalTheory.BeProps
