-- Prove2me | solution 1 for GroundTheory.Global.eventually_splitsCompletely_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:57.095082+00:00
-- url     : https://prove2.me/submissions/cd7da99b-15c2-4f1e-8a8c-5c7d50f14a4d

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Theorems.hex_83.hex_6d.Thm_GroundTheory_Global_SplitsCompletely_of_liesOver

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
variable (K)
namespace GroundTheory.Global
theorem _root_.solution
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, SplitsCompletely L v) :
    ∀ᶠ v' : HeightOneSpectrum (𝓞 K') in cofinite, SplitsCompletely L v' :=
  ((tendsto_below (K := K) (L := K')).eventually h).mono fun v' hv' ↦ hv'.of_liesOver v'
end GroundTheory.Global
