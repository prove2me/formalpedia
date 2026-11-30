-- Prove2me | solution 1 for GroundTheory.Global.SplitsCompletely.of_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:37.643645+00:00
-- url     : https://prove2.me/submissions/0e34c8fe-86c4-483c-b381-3f7017f3a42c

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange
noncomputable section
variable {K K' L : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L]
  [NumberField L] [Algebra K K'] [Algebra K' L] [Algebra K L] [IsScalarTower K K' L]
omit [NumberField K] [NumberField L]
namespace GroundTheory.Global
namespace SplitsCompletely
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : SplitsCompletely L v)
    (v' : HeightOneSpectrum (𝓞 K')) [v'.asIdeal.LiesOver v.asIdeal] : SplitsCompletely L v' := by
  intro w hw
  have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.asIdeal v'.asIdeal v.asIdeal
  obtain ⟨he, hf⟩ := hv w this
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) v'.asIdeal w.asIdeal] at he
  rw [Ideal.inertiaDeg_tower (R := 𝓞 K) v'.asIdeal w.asIdeal] at hf
  exact ⟨(mul_eq_one.1 he).2, (mul_eq_one.1 hf).2⟩
end SplitsCompletely
end GroundTheory.Global
