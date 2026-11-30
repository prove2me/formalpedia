-- Prove2me | solution 1 for GlobalTheory.LeviIso.isRadial_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:03.819396+00:00
-- url     : https://prove2.me/submissions/3977e595-eb16-4e0c-af98-65f3bfb9cbc0

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProd
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_LeviIso_SublevelLe_mono
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_LeviIso_volume_prod_norm_sq_le
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_LeviIso_IsRadial_sublevelLe
import Theorems.hex_23.hex_40.Thm_GlobalTheory_LeviIso_isRadial_of_sublevelLe
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.LeviIso
namespace GlobalTheory.LeviIso
theorem _root_.solution : ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (q : X → ℝ) (p : Y → ℝ) (d e : ℕ), Measurable q → Measurable p → (∀ x, 0 ≤ q x) → (∀ y, 0 ≤ p y) → IsRadial μ q d → IsRadial ν p e → IsRadial (μ.prod ν) (fun z => q z.1 + p z.2) (d + e) := by
  intro X Y _ _ μ ν _ _ q p d e hq hp hq0 hp0 h1 h2
  refine isRadial_of_sublevelLe fun c c1 c2 => ?_
  obtain ⟨T, hT, a1, a2⟩ := h1.sublevelLe hq hq0 c1 c2
  obtain ⟨T', hT', b1, b2⟩ := h2.sublevelLe hp hp0 c1 c2
  refine ⟨min T T', lt_min hT hT', fun t ht => ?_, fun t ht => ?_⟩
  · have := SublevelLe.prod c2 hq (by fun_prop) hp (by fun_prop) (fun _ => by positivity) hp0
      (a1.mono (min_le_left _ _)) (b1.mono (min_le_right _ _)) t ht
    rwa [volume_prod_norm_sq_le] at this
  · have := SublevelLe.prod c2 (by fun_prop) hq (by fun_prop) hp hq0 (fun _ => by positivity)
      (a2.mono (min_le_left _ _)) (b2.mono (min_le_right _ _)) t ht
    rwa [volume_prod_norm_sq_le] at this
end GlobalTheory.LeviIso
