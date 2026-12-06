-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.resIso_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:09.44466+00:00
-- url     : https://prove2.me/submissions/c44b5b77-97bc-480e-a86a-be160c3056da

import Mathlib
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
import Theorems.hex_15.hex_66.Thm_DiscreteGroups_sglob_DzType_exists_resIso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : ResIso :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ g _ n A v hv w' h' hvN hwN K _ red hr hk =>
    exists_resIso g n A v hv w' h' hvN hwN K red hr hk
end DiscreteGroups.sglob.DzType
