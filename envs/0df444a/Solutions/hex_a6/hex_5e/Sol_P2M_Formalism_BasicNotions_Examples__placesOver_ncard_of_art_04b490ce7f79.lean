-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_art_04b490ce7f79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:31:56.694635+00:00
-- url     : https://prove2.me/submissions/bd604944-a6ce-4e1f-b205-bcf219d93b12

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Theorems.hex_90.hex_92.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2
import Theorems.hex_9c.hex_3d.Thm_Formalism_HC_D7_frob_iff
import Theorems.hex_0e.hex_7e.Thm_Formalism_HC_HostAx_frob_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hpN : p.Coprime H.condN)
    (hart : H.art (ZMod.unitOfCoprime p hpN) = 1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by
  refine placesOver_ncard_of_frob H p ((Nat.Prime.coprime_iff_not_dvd hp.out).1 hpN) ?_
  intro P _ _ σ hσ
  rw [(H.frob_iff p hpN P σ).1 hσ, hart]
end Formalism.BasicNotions.Examples₂
