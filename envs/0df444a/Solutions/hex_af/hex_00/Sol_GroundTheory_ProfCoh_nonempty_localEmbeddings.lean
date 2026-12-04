-- Prove2me | solution 1 for GroundTheory.ProfCoh.nonempty_localEmbeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:28:49.131646+00:00
-- url     : https://prove2.me/submissions/a3ff33bc-487d-46b7-be04-fd43d26562b1

import Mathlib
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Places
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
import Definitions.hex_c9.hex_70.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits
import Theorems.hex_06.hex_13.Thm_GroundTheory_ProfCoh_nonempty_algHom_of_isSepClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global FiniteSubfield
  IdeleLimit DirectSum
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
namespace GroundTheory.ProfCoh
theorem _root_.solution : Nonempty (LocalEmbeddings K) :=
  ⟨⟨fun _ => Classical.choice nonempty_algHom_of_isSepClosed,
    fun _ => Classical.choice nonempty_algHom_of_isSepClosed⟩⟩
end GroundTheory.ProfCoh
