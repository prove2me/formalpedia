-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.countable_adapted_threshold_witness_measure_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:05:27.440017+00:00
-- url     : https://prove2.me/submissions/51a504f3-a259-42da-a1dd-a7c980d3b225

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_80.hex_34.Thm_Kyprianou_Ch10_LampertiRepair_first_history_witness_measure_bounds
import Mathlib.Probability.Process.Filtration
import Mathlib.Data.Finset.Sort

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P Q : Measure Ω)
    (F : Filtration Time m) (b : Time) (τ : ℕ → Time) (hτ : ∀ i, b ≤ τ i)
    (E : Time → Set Ω) (hE : ∀ t ≥ b, MeasurableSet[F t] (E t))
    (L U : Mass) (hU : ∀ A : Set Ω, MeasurableSet A → Q A ≤ U * P A)
    (hL : ∀ t ≥ b, ∀ A : Set Ω, MeasurableSet[F t] A → A ⊆ E t → L * P A ≤ Q A) :
    L * P (⋃ n, E (τ n)) ≤ Q univ := by
  let V (n : ℕ) := ⋃ k : {k : ℕ // k ≤ n}, E (τ k.val)
  have hMon : Monotone V := by
    intro n p h w hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨k.val,k.2.trans h⟩,hk⟩
  have hUnion : (⋃ n, E (τ n)) = ⋃ n, V n := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨n,le_rfl⟩,hn⟩⟩
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp hn
      exact mem_iUnion.mpr ⟨k.val,hk⟩
  rw [hUnion,hMon.measure_iUnion,ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  let S := (Finset.range (n+1)).image τ
  let t := S.orderEmbOfFin rfl
  let G : Filtration (Fin S.card) m :=
    ⟨fun i => F (t i),fun _ _ h => F.mono (t.monotone h),fun i => F.le _⟩
  have ht (i : Fin S.card) : b ≤ t i := by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl i)
    exact hk ▸ hτ k
  have hB := (Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds P Q G
    (fun i => E (t i)) (fun i => hE (t i) (ht i)) L U fun i A hA hsub =>
      ⟨hL (t i) (ht i) A hA hsub,hU A (G.le _ _ hA)⟩).1
  refine ((mul_le_mul' le_rfl (measure_mono ?_)).trans hB).trans (measure_mono (subset_univ _))
  intro w hw
  obtain ⟨k,hk⟩ := mem_iUnion.mp hw
  have hs : τ k.val ∈ S := Finset.mem_image.mpr
    ⟨k.val,Finset.mem_range.mpr (Nat.lt_succ_of_le k.2),rfl⟩
  have hRange : Set.range t = S := S.range_orderEmbOfFin rfl
  obtain ⟨i,hi⟩ := (show τ k.val ∈ Set.range t by rw [hRange]; exact hs)
  exact mem_iUnion.mpr ⟨i,hi.symm ▸ hk⟩
