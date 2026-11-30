-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.completeFin
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:47:32.022695+00:00
-- url     : https://prove2.me/submissions/c10d1686-0ebc-4055-89a7-145b1be886ee

import Definitions.hex_50.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_CompleteFin
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] [Module.Finite R M], IsAdicComplete I M  := by
  intro R _ M _ _ _ I _ _
  have hH : IsHausdorff I M := IsHausdorff.of_le_jacobson I M (IsAdicComplete.le_jacobson_bot I)
  have hP : IsPrecomplete I M := by
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R M
    refine ⟨fun f hf => ?_⟩
    have mapI : ∀ n : ℕ, (I ^ n • ⊤ : Submodule R (Fin m → R)).map π = I ^ n • ⊤ := by
      intro n
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
    have hd : ∀ n, ∃ d ∈ (I ^ n • ⊤ : Submodule R (Fin m → R)), π d = f (n+1) - f n := by
      intro n
      have h1 := (hf (Nat.le_succ n))
      rw [SModEq.sub_mem] at h1
      have : f (n+1) - f n ∈ (I ^ n • ⊤ : Submodule R M) := by
        rw [← neg_sub]; exact neg_mem h1
      rw [← mapI] at this
      exact this
    choose d hdm hdπ using hd
    obtain ⟨g0, hg0⟩ := hπ (f 0)
    let g : ℕ → (Fin m → R) := fun n => g0 + ∑ i ∈ Finset.range n, d i
    have hg : ∀ n, π (g n) = f n := by
      intro n
      simp only [g, map_add, map_sum, hg0, hdπ]
      rw [Finset.sum_range_sub f]; abel
    have comp : ∀ (n : ℕ) (x : Fin m → R), x ∈ (I ^ n • ⊤ : Submodule R (Fin m → R)) ↔ ∀ j, x j ∈ (I ^ n • ⊤ : Submodule R R) := by
      intro n x
      constructor
      · intro hx j
        have : (LinearMap.proj (R := R) (φ := fun _ : Fin m => R) j) x ∈ (I ^ n • ⊤ : Submodule R (Fin m → R)).map (LinearMap.proj j) := ⟨x, hx, rfl⟩
        rw [Submodule.map_smul''] at this
        exact Submodule.smul_mono le_rfl le_top this
      · intro hx
        rw [pi_eq_sum_univ' x]
        refine Submodule.sum_mem _ fun j _ => ?_
        have h1 : x j ∈ I ^ n := by
          have := hx j
          rwa [smul_eq_mul, Ideal.mul_top] at this
        exact Submodule.smul_mem_smul h1 Submodule.mem_top
    have gc : ∀ {a b : ℕ}, a ≤ b → g a - g b ∈ (I ^ a • ⊤ : Submodule R (Fin m → R)) := by
      intro a b hab
      have : g b - g a = ∑ i ∈ Finset.Ico a b, d i := by
        simp only [g, Finset.sum_Ico_eq_sub _ hab]; abel
      rw [← neg_sub, this]
      refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
      exact Submodule.smul_mono (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1) le_rfl (hdm i)
    have lim : ∀ j, ∃ L : R, ∀ n, g n j ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
      intro j
      refine IsPrecomplete.prec inferInstance (f := fun n => g n j) fun {a b} hab => ?_
      rw [SModEq.sub_mem]
      exact (comp a _).mp (gc hab) j
    choose L hL using lim
    refine ⟨π L, fun n => ?_⟩
    rw [SModEq.sub_mem, ← hg n, ← map_sub, ← mapI]
    refine Submodule.mem_map_of_mem ((comp n _).mpr fun j => ?_)
    exact SModEq.sub_mem.mp (hL j n)
  exact { hH, hP with }
