-- Prove2me | solution 1 for ConservativeAD.AutoDiff.reverse_eq_forward
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:24.58971+00:00
-- url     : https://prove2.me/submissions/c8074b7c-bc8f-47f6-9c7e-37155f8c968f

import Mathlib
import Definitions.hex_f9.hex_71.Def_ConservativeAD_AutoDiff_Program

open ConservativeAD.AutoDiff

private def active (q m : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun j => j.val < m

private theorem mem_active {q m : ℕ} {j : Fin q} :
    j ∈ active q m ↔ j.val < m := by
  simp [active]

private theorem expand_row {p q : ℕ} (P : Program p q) (d : P.Choice)
    (k : Fin q) (hk : p ≤ k.val) :
    ∑ j ∈ active q k.val, P.lift k (d k) j • P.fwdRow d j = P.fwdRow d k := by
  rw [Program.fwdRow, dif_neg (not_lt.mpr hk)]
  simp only [Program.lift, PiLp.toLp_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (P.parents k).get i ∈ active q k.val :=
    mem_active.mpr (P.parents_lt k _ (List.get_mem _ _))
  rw [Finset.sum_eq_single_of_mem _ hi]
  · simp
  · intro j _ hne
    rw [if_neg (Ne.symm hne), zero_smul]

-- Only unprocessed nodes contribute to this weighted sum of forward rows.
private theorem reverse_invariant {p q : ℕ} (P : Program p q) (d : P.Choice)
    (n : ℕ) (hn : n ≤ q - p) :
    ∑ j ∈ active q (q - n), P.revState d n j • P.fwdRow d j = P.forward d := by
  induction n with
  | zero =>
    have ho : P.output ∈ active q (q - 0) := mem_active.mpr P.output.isLt
    rw [Finset.sum_eq_single_of_mem _ ho]
    · simp [Program.revState, Program.forward]
    · intro j _ hne
      simp [Program.revState, Pi.single_eq_of_ne hne]
  | succ n ih =>
    have hn' : n < q - p := hn
    specialize ih (by omega)
    let k : Fin q := ⟨q - 1 - n, by omega⟩
    have hk : p ≤ k.val := by dsimp [k]; omega
    have hcut : q - (n + 1) = k.val := by dsimp [k]; omega
    have hsplit : active q (q - n) = insert k (active q k.val) := by
      ext j
      simp only [Finset.mem_insert, mem_active, Fin.ext_iff]
      omega
    have hnot : k ∉ active q k.val := by simp [mem_active]
    rw [hsplit, Finset.sum_insert hnot] at ih
    rw [hcut, Program.revState, dif_pos hn']
    change (∑ j ∈ active q k.val,
      (P.revState d n j + P.revState d n k * P.lift k (d k) j) • P.fwdRow d j) = _
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [expand_row P d k hk, add_comm]
    exact ih

theorem solution {p q : ℕ} (P : Program p q) (d : P.Choice) :
    P.reverse d = P.forward d := by
  have h := reverse_invariant P d (q - p) le_rfl
  have hcut : q - (q - p) = p := by have := P.p_lt_q; omega
  rw [hcut] at h
  rw [← h]
  ext i
  let k : Fin q := ⟨i.val, lt_trans i.isLt P.p_lt_q⟩
  have hk : k ∈ active q p := mem_active.mpr i.isLt
  change _ = EuclideanSpace.proj (𝕜 := ℝ) i (∑ j ∈ active q p,
    P.revState d (q - p) j • P.fwdRow d j)
  rw [map_sum, Finset.sum_eq_single_of_mem k hk]
  · rw [Program.fwdRow, dif_pos (mem_active.mp hk)]
    simp [EuclideanSpace.single, k, Program.reverse]
  · intro j hj hne
    have hj' := mem_active.mp hj
    have hji : i ≠ (⟨j.val, hj'⟩ : Fin p) :=
      fun he => hne (Fin.ext (congrArg (@Fin.val p) he.symm))
    rw [Program.fwdRow, dif_pos hj']
    simp [EuclideanSpace.single, hji]
