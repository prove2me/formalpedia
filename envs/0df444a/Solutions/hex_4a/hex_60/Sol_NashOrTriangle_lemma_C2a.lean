-- Prove2me | solution 1 for NashOrTriangle.lemma_C2a
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:01:34.200991+00:00
-- url     : https://prove2.me/submissions/8048a73b-ea66-4512-a1e7-541233cb29f6

import Mathlib
import Definitions.hex_bc.hex_f8.Def_NatureSLT_GrowthFunction_vcDim
import Definitions.hex_93.hex_f4.Def_NashOrTriangle_IsBinary
import Definitions.hex_11.hex_07.Def_NashOrTriangle_HasTriangle

open NashOrTriangle

namespace NashOrTriangleAux

theorem tri_from {A B : Type} (M : A → B → ℚ) {t : ℕ} (a : Fin t → A) (b : Fin t → B)
    (h : ∀ i j, M (a i) (b j) = 1 ↔ i ≤ j) : IsTriangle M a b := by
  refine ⟨fun i i' e => ?_, fun j j' e => ?_, h⟩
  · have h1 := (h i i).mpr le_rfl
    rw [e] at h1
    have h2 := (h i' i').mpr le_rfl
    rw [← e] at h2
    exact le_antisymm ((h i i').mp h2) ((h i' i).mp h1)
  · have h1 := (h j j).mpr le_rfl
    rw [e] at h1
    have h2 := (h j' j').mpr le_rfl
    rw [← e] at h2
    exact le_antisymm ((h j j').mp h1) ((h j' j).mp h2)

end NashOrTriangleAux

theorem solution {A B : Type} [Countable A] [Countable B] [Nonempty A] [Nonempty B]
    (M : A → B → ℚ) (t : ℕ) (hM : IsBinary M) (hT : ¬ HasTriangle M t) :
    NatureSLT.GrowthFunction.vcDim (fun (a : A) (b : B) => decide (M a b = 1)) ≤ ((t - 1 : ℕ) : ℕ∞) ∧
    NatureSLT.GrowthFunction.vcDim (fun (b : B) (a : A) => decide (M a b = 1)) ≤ ((t - 1 : ℕ) : ℕ∞) := by
  constructor
  · unfold NatureSLT.GrowthFunction.vcDim
    refine iSup₂_le ?_
    rintro h ⟨z, hz⟩
    rw [Nat.cast_le]
    by_contra hc
    have hth : t ≤ h := by omega
    choose α hα using fun i : Fin t => hz (fun k => decide ((i : ℕ) ≤ k))
    refine hT ⟨α, fun j => z (Fin.castLE hth j), NashOrTriangleAux.tri_from M _ _ fun i j => ?_⟩
    have h1 := hα i (Fin.castLE hth j)
    simp only [Fin.val_castLE, decide_eq_decide] at h1
    exact h1
  · unfold NatureSLT.GrowthFunction.vcDim
    refine iSup₂_le ?_
    rintro h ⟨z, hz⟩
    rw [Nat.cast_le]
    by_contra hc
    have hth : t ≤ h := by omega
    choose β hβ using fun j : Fin t => hz (fun k => decide ((k : ℕ) ≤ j))
    refine hT ⟨fun i => z (Fin.castLE hth i), β, NashOrTriangleAux.tri_from M _ _ fun i j => ?_⟩
    have h1 := hβ j (Fin.castLE hth i)
    simp only [Fin.val_castLE, decide_eq_decide] at h1
    exact h1
