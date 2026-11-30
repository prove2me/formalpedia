-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:36.636423+00:00
-- url     : https://prove2.me/submissions/509486e4-6315-4ee8-b45a-e4574588937a

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_48.hex_6c.Thm_GroundTheory_Global_infiniteAdeleInl_add_finiteAdeleInr
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_00.hex_3d.Thm_GroundTheory_Global_adelicChar_infiniteAdeleInl
import Theorems.hex_49.hex_17.Thm_GroundTheory_Global_localAdelicChar_eq_one_of_mem
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles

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
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : 𝔸[K]) :
    adelicChar K x = (∏ w : InfinitePlace K, infiniteAdelicChar K w (x.1 w)) *
      ∏ᶠ v, localAdelicChar K v (x.2 v) := by
  classical
  have hS := Filter.eventually_cofinite.mp x.2.2
  set S := hS.toFinset
  have hmemS : ∀ u, u ∉ S → x.2 u ∈ u.adicCompletionIntegers K := fun u hu => by
    have h := hu
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    exact h
  obtain ⟨f, hfdef⟩ : ∃ f : FiniteAdeleRing (𝓞 K) K,
      f = ∑ v ∈ S, finiteAdeleSingleAdd v (x.2 v) := ⟨_, rfl⟩
  have hrest : x.2 - f ∈ finiteInvDifferent K := by
    intro u
    have hsum : f u = ∑ v ∈ S, finiteAdeleSingleAdd v (x.2 v) u := hfdef ▸
      map_sum (RestrictedProduct.evalAddMonoidHom
        (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) u) _ S
    show x.2 u - f u ∈ localInvDifferent u
    rw [hsum]
    by_cases hu : u ∈ S
    · rw [Finset.sum_eq_single_of_mem u hu (fun v _ hv => finiteAdeleSingleAdd_apply_of_ne
        (Ne.symm hv) _), finiteAdeleSingleAdd_apply_self, sub_self]
      exact zero_mem _
    · rw [Finset.sum_eq_zero (fun v hv => finiteAdeleSingleAdd_apply_of_ne
        (by rintro rfl; exact hu hv) _), sub_zero]
      exact mem_localInvDifferent_of_mem (hmemS u hu)
  have hf : finiteAdeleInr f + finiteAdeleInr (x.2 - f) = finiteAdeleInr (K := K) x.2 := by
    rw [← map_add, add_sub_cancel]
  have hx : x = infiniteAdeleInl x.1 + finiteAdeleInr f + finiteAdeleInr (x.2 - f) := by
    rw [add_assoc, hf, infiniteAdeleInl_add_finiteAdeleInr]
  have h1 : adelicChar K (finiteAdeleInr (x.2 - f)) = 1 := by
    rw [adelicChar_of_mem_invDifferentAdeles
      (mem_invDifferentAdeles.mpr (by rw [finiteAdeleInr_snd]; exact hrest)),
      finiteAdeleInr_fst, map_zero, neg_zero, AddChar.map_zero_eq_one]
  have h2 : adelicChar K (finiteAdeleInr f) = ∏ v ∈ S, localAdelicChar K v (x.2 v) := by
    rw [hfdef, map_sum, addChar_map_finsetSum]
    rfl
  have h3 : ∏ᶠ v, localAdelicChar K v (x.2 v) = ∏ v ∈ S, localAdelicChar K v (x.2 v) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra hvS
    exact hv (localAdelicChar_eq_one_of_mem (mem_localInvDifferent_of_mem (hmemS v hvS)))
  conv_lhs => rw [hx]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h1, mul_one, h2, h3,
    adelicChar_infiniteAdeleInl]
end GroundTheory.Global
