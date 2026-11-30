-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloudIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:12:21.794128+00:00
-- url     : https://prove2.me/submissions/fd009f6c-30eb-4f3c-926e-c5f45777c0ef

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_ab.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatRetract
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_8f.hex_8e.Def_Lemmata_DualWeylPullback_DualWeylPull
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Theorems.hex_58.hex_49.Thm_Formalism_MainNotions_flipOneThree_Pf_retract_one
import Theorems.hex_3a.hex_ff.Thm_Formalism_MainNotions_flipOneThree_Pf_iso_ten

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hCD : CartanDomain) (hCO : CartanOnto) : CloudIsoP := by
  classical
  intro O K _ _ _ _ _ _ w hw n' m mu ze hmu hze M hM z hz hprim F hF hzF
  choose ρ hρ1 hρ2 using fun s =>
    retract_one hCD hCO w hw m (mu s) (ze s) (hmu s) (hze s) (M s) (hM s) (z s) (hz s) (hprim s)
  exact iso_ten (fun s => dualWeyl K (m + 1) (m + 1) (nuOf (mu s))) (fun s => H0 O m (mu s) (M s))
    (fun s => H0 O m (mu s + ze s) (M s)) z ρ hρ1 hρ2 F hF hzF
end Formalism.MainNotions.flipOneThree.Pf
