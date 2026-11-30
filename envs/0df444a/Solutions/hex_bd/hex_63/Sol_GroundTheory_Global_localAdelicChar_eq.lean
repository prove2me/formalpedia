-- Prove2me | solution 1 for GroundTheory.Global.localAdelicChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:16:12.122556+00:00
-- url     : https://prove2.me/submissions/111b201a-a695-44ec-b914-26dd814b6685

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_1a.hex_65.Thm_GroundTheory_Global_finitePlaceIncl_apply
import Theorems.hex_9a.hex_86.Thm_GroundTheory_Global_localAdelicChar_apply
import Theorems.hex_0e.hex_54.Thm_GroundTheory_Global_adelicChar_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) {k : K}
    (hk : y - k ∈ localInvDifferent v)
    (hk' : ∀ u ≠ v, (k : u.adicCompletion K) ∈ localInvDifferent u) :
    localAdelicChar K v y = 𝐞 (Algebra.trace ℚ K k) := by
  rw [localAdelicChar_apply, adelicChar_eq (k := k)]
  · rw [finitePlaceIncl_apply, finiteAdeleInr_fst, zero_sub, map_neg (infiniteTrace K), neg_neg,
      infiniteTrace_algebraMap]
  · intro u
    show finiteAdeleSingleAdd v y u - (k : u.adicCompletion K) ∈ localInvDifferent u
    by_cases hu : u = v
    · subst hu
      rwa [finiteAdeleSingleAdd_apply_self]
    · rw [finiteAdeleSingleAdd_apply_of_ne hu, zero_sub]
      exact neg_mem (hk' u hu)
end GroundTheory.Global
