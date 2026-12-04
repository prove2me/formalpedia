-- Prove2me | solution 1 for GroundTheory.Global.Artin.under_eq_iff_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:46:26.554272+00:00
-- url     : https://prove2.me/submissions/49a1bdc7-2eb0-4257-a6aa-1fbb7b9b9e4a

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
omit [NumberField K] [NumberField L] [IsGalois K L]
namespace GroundTheory.Global.Artin
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (u : HeightOneSpectrum (𝓞 (fixedField H))) :
    u.under (𝓞 K) = v ↔ u.asIdeal.LiesOver v.asIdeal := by
  rw [HeightOneSpectrum.ext_iff, Ideal.liesOver_iff, HeightOneSpectrum.under_asIdeal, eq_comm]
end GroundTheory.Global.Artin
