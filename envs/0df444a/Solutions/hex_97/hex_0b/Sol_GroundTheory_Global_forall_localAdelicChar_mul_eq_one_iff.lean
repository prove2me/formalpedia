-- Prove2me | solution 1 for GroundTheory.Global.forall_localAdelicChar_mul_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:28.003944+00:00
-- url     : https://prove2.me/submissions/df9e9e30-a449-4df8-a66b-c3fd8d8256dd

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_20.hex_41.Thm_GroundTheory_Global_exists_sub_mem_adicCompletionIntegers_and_forall_ne
import Theorems.hex_49.hex_17.Thm_GroundTheory_Global_localAdelicChar_eq_one_of_mem
import Theorems.hex_3e.hex_a5.Thm_GroundTheory_Global_localAdelicChar_coe
import Theorems.hex_66.hex_a7.Thm_GroundTheory_Global_mul_mem_localInvDifferent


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    (∀ a ∈ v.adicCompletionIntegers K, localAdelicChar K v (a * x) = 1) ↔
      x ∈ localInvDifferent v := by
  refine ⟨fun h => ?_, fun hx a ha => localAdelicChar_eq_one_of_mem
    (mul_mem_localInvDifferent ha hx)⟩
  obtain ⟨k, hk, hk'⟩ := exists_sub_mem_adicCompletionIntegers_and_forall_ne v x
  have htr : ∀ a : 𝓞 K,
      Algebra.trace ℚ K (k * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range := by
    intro a
    have hb' : ∀ u ≠ v, ((k * algebraMap (𝓞 K) K a : K) : u.adicCompletion K) ∈
        localInvDifferent u := fun u hu => mem_localInvDifferent_of_mem (by
      rw [coe_mul_adicCompletion]
      exact mul_mem (hk' u hu) (coe_algebraMap_mem_adicCompletionIntegers u a))
    have h1 := localAdelicChar_coe v hb'
    have hbx : ((k * algebraMap (𝓞 K) K a : K) : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) * x -
          ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) * (x - k) := by
      rw [coe_mul_adicCompletion]
      ring
    rw [hbx, AddChar.map_sub_eq_div, h _ (coe_algebraMap_mem_adicCompletionIntegers v a),
      localAdelicChar_eq_one_of_mem (mul_mem_localInvDifferent
        (coe_algebraMap_mem_adicCompletionIntegers v a) (mem_localInvDifferent_of_mem hk)),
      div_one, eq_comm, fourierChar_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by exact_mod_cast hn.symm⟩
  have hk_mem := (forall_mul_mem_iff_forall_trace_mem K k).mpr htr
  intro y hy
  obtain ⟨z, hz⟩ := hk_mem y hy
  have : x * ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) =
      ((k * algebraMap (𝓞 K) K y : K) : v.adicCompletion K) +
        (x - k) * ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) := by
    rw [coe_mul_adicCompletion]
    ring
  rw [this, ← hz]
  exact add_mem (coe_algebraMap_mem_adicCompletionIntegers v z)
    (mul_mem hk (coe_algebraMap_mem_adicCompletionIntegers v y))
end GroundTheory.Global
