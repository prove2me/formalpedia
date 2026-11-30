-- Prove2me | solution 1 for GroundTheory.Global.exists_localAdelicChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:41:32.542492+00:00
-- url     : https://prove2.me/submissions/0e3d4127-25f8-49b9-9a45-b72dd2c367f9

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_20.hex_41.Thm_GroundTheory_Global_exists_sub_mem_adicCompletionIntegers_and_forall_ne
import Theorems.hex_bd.hex_63.Thm_GroundTheory_Global_localAdelicChar_eq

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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) :
    ∃ k : K, y - k ∈ v.adicCompletionIntegers K ∧
      (∀ u ≠ v, (k : u.adicCompletion K) ∈ u.adicCompletionIntegers K) ∧
      localAdelicChar K v y = 𝐞 (Algebra.trace ℚ K k) := by
  obtain ⟨k, hk, hk'⟩ := exists_sub_mem_adicCompletionIntegers_and_forall_ne v y
  exact ⟨k, hk, hk', localAdelicChar_eq v y (mem_localInvDifferent_of_mem hk)
    fun u hu => mem_localInvDifferent_of_mem (hk' u hu)⟩
end GroundTheory.Global
