-- Prove2me | solution 1 for EuclideanGallaiCore.subspace_congruence_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:28:13.255014+00:00
-- url     : https://prove2.me/submissions/7fa07b90-2b69-4bba-8953-d507974e07eb

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem solution {d : Nat} (H : (Fin d → Int) → Prop)
    (h0 : H (fun _ => 0))
    (hneg : ∀ v, H v → H (fun i => -v i))
    (hadd : ∀ u v, H u → H v → H (fun i => u i + v i)) :
    let rel := fun (x y : Fin d → Int) => H (fun i => x i - y i)
    (∀ x, rel x x) ∧
    (∀ x y, rel x y → rel y x) ∧
    (∀ x y z, rel x y → rel y z → rel x z) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have : (fun i => x i - x i) = (fun _ => (0 : Int)) := by funext i; omega
    rw [this]; exact h0
  · intro x y hxy
    have : (fun i => y i - x i) = (fun i => -(x i - y i)) := by funext i; omega
    rw [this]; exact hneg _ hxy
  · intro x y z hxy hyz
    have : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := by funext i; omega
    rw [this]; exact hadd _ _ hxy hyz
