-- Prove2me | solution 1 for Formalism.L2.Host.range_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:47:05.253963+00:00
-- url     : https://prove2.me/submissions/215cd054-1403-4084-8608-0d8b0568ca93

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Theorems.hex_76.hex_48.Thm_Formalism_FrobeniusOrbits_Cond_top_adjoin
import Theorems.hex_14.hex_68.Thm_Formalism_FrobeniusOrbits_Cond_z_spec
import Theorems.hex_2b.hex_5e.Thm_Formalism_L2_Host_cycQ_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
theorem _root_.solution (M : ℕ) [NeZero M] (κ : CyclotomicField M ℚ →ₐ[ℚ] Qb) : κ.fieldRange = cycQ M := by
  have hz : IsPrimitiveRoot (κ (Cond.z M)) M := (Cond.z_spec M).map_of_injective κ.toRingHom.injective
  rw [AlgHom.fieldRange_eq_map, ← Cond.top_adjoin M, adjoin_map, Set.image_singleton, cycQ_eq hz]
end Formalism.L2.Host
