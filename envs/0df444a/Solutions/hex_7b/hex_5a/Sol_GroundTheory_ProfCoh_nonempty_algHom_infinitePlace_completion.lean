-- Prove2me | solution 1 for GroundTheory.ProfCoh.nonempty_algHom_infinitePlace_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:44:20.036839+00:00
-- url     : https://prove2.me/submissions/dbdfcebe-b603-4bad-8334-8da87c5fa18e

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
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
open CategoryTheory
universe u
open NumberField IsDedekindDomain
variable {K Ω Kv Ωv : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
omit [NumberField K] [IsGalois K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsSepClosure K Ω] (v : InfinitePlace K) :
    Nonempty (Ω →ₐ[K] AlgebraicClosure v.Completion) :=
  nonempty_algHom_of_isSepClosed
end GroundTheory.ProfCoh
