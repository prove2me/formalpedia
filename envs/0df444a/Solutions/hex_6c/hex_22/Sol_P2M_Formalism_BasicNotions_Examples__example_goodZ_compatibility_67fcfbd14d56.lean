-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__example_goodZ_compatibility_67fcfbd14d56
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:07.124451+00:00
-- url     : https://prove2.me/submissions/732fa498-3b71-4642-9be1-cb75f51d4bc2

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj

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
theorem _root_.solution (what₂ : Rows.Data R) (h : NHyp H what₂) :
    ∀ i x, x ∈ (ndToy H what₂ h).Zgood i ↔
      x ∈ Formalism.MainNotions.N.ZgoodN (ndToy H what₂ h) (nautToy H what₂ h) i :=
  fun i => i.elim
end Formalism.BasicNotions.Examples₂
