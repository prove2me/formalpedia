-- Prove2me | solution 1 for P2M_GroundTheory_Variant__N1_finrank_initialCoordSubspace_f27b53e5e746
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:27:31.304202+00:00
-- url     : https://prove2.me/submissions/0c1675c7-1b92-4017-beee-009613e03fa2

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Theorems.hex_7f.hex_19.Thm_P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
namespace GroundTheory.Variant₂.N1
theorem _root_.solution {K : Type*} [Field K] {n k : ℕ} (h : k ≤ n) :
    Module.finrank K (initialCoordSubspace k : Submodule K (Fin n → K)) = k := by
  let P : (Fin n → K) →ₗ[K] ({i : Fin n // k ≤ (i : ℕ)} → K) :=
    LinearMap.pi (fun i => LinearMap.proj i.1)
  have hker : LinearMap.ker P = initialCoordSubspace k := by
    ext v
    simp only [LinearMap.mem_ker, mem_initialCoordSubspace]
    constructor
    · intro hv i hi
      exact congrFun hv ⟨i, hi⟩
    · intro hv
      funext i
      exact hv i.1 i.2
  have hsurj : Function.Surjective P := by
    intro f
    refine ⟨fun i => if hi : k ≤ (i : ℕ) then f ⟨i, hi⟩ else 0, ?_⟩
    funext i
    simp [P, i.2]
  have hrange : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have key := LinearMap.finrank_range_add_finrank_ker P
  rw [hrange, finrank_top, hker, Module.finrank_fin_fun,
    Module.finrank_fintype_fun_eq_card] at key
  have e : {i : Fin n // (i : ℕ) < k} ≃ Fin k :=
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun j => ⟨⟨j, lt_of_lt_of_le j.2 h⟩, j.2⟩
      left_inv := fun i => rfl
      right_inv := fun j => rfl }
  have hc1 : Fintype.card {i : Fin n // (i : ℕ) < k} = k := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hc2 : Fintype.card {i : Fin n // k ≤ (i : ℕ)} =
      Fintype.card {i : Fin n // ¬ ((i : ℕ) < k)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun i => not_lt.symm))
  have hc3 := Fintype.card_subtype_compl (fun i : Fin n => (i : ℕ) < k)
  rw [Fintype.card_fin] at hc3
  have hle : Fintype.card {i : Fin n // (i : ℕ) < k} ≤ n := by omega
  omega
end GroundTheory.Variant₂.N1
