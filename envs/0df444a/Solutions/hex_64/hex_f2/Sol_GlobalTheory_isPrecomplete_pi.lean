-- Prove2me | solution 1 for GlobalTheory.isPrecomplete_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:46.65876+00:00
-- url     : https://prove2.me/submissions/b7e2d7d9-96b2-40b6-9eeb-bdcc81680c4f

import Mathlib
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WittFrobeniusPowEqOne
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory
open WittVector
namespace GlobalTheory
theorem _root_.solution {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    (ι : Type*) [Finite ι] : IsPrecomplete I (ι → R) := by
  classical
  cases nonempty_fintype ι
  have coord : ∀ (J : Ideal R) (x : ι → R),
      x ∈ (J • ⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ (J • ⊤ : Submodule R R) := by
    intro J x
    constructor
    · intro hx i
      have h1 := Submodule.mem_map_of_mem (f := (LinearMap.proj i : (ι → R) →ₗ[R] R)) hx
      rw [Submodule.map_smul''] at h1
      exact Submodule.smul_mono le_rfl le_top h1
    · intro hx
      have hsum : x = ∑ i, (x i) • (Pi.single i (1 : R) : ι → R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : x i ∈ J := by simpa using hx i
      exact Submodule.smul_mem_smul hi Submodule.mem_top
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ i, ∃ L : R, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    intro i
    refine IsPrecomplete.prec inferInstance (f := fun n => f n i) ?_
    intro m n hmn
    have := hf hmn
    rw [SModEq.sub_mem, coord] at this
    rw [SModEq.sub_mem]
    exact this i
  choose L hL using hc
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, coord]
  intro i
  have := hL i n
  rwa [SModEq.sub_mem] at this
end GlobalTheory
