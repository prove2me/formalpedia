-- Prove2me | solution 1 for Kyprianou.Ch03.levy_pastIncs_indep_successive_future
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:03:37.982896+00:00
-- url     : https://prove2.me/submissions/7ae0868b-8124-4bc5-bd2c-ab8909ac3c6e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_4a.hex_4a.Thm_Kyprianou_Ch03_levy_concat_grid_mono
import Theorems.hex_04.hex_19.Thm_Kyprianou_Ch03_levy_concat_inc_reindex

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

set_option autoImplicit false

/-!
Wormhole (Alpöge-style / math.PR ← math.CO):
full-grid `HasIndepIncrements` → `iIndepFun` → `indepFun_finset` (past/future blocks)
→ reindex to successive past vs successive post-`τ` increments.

Open Fin-bookkeeping leaves: `levy_concat_grid_mono`, `levy_concat_inc_reindex`.
-/

open Kyprianou.Ch03 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (he0 : e 0 = 0) (he_mono : Monotone e)
    (helast : e (Fin.last k) = τ) (he_le : ∀ i, e i ≤ τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (hlags : Monotone lags) (h0 : lags 0 = 0)
    (hXmeas : ∀ t : NNReal, Measurable (X t)) :
    IndepFun
      (fun ω (j : Fin k) => X (e j.succ) ω - X (e j.castSucc) ω)
      (fun ω (i : Fin m) => X (τ + lags i.succ) ω - X (τ + lags i.castSucc) ω)
      P := by
  classical
  let n : ℕ := k + m
  let times : Fin (n + 1) → NNReal := fun i =>
    if h : (i : ℕ) ≤ k then e ⟨i, Nat.lt_succ_of_le h⟩
    else τ + lags ⟨(i : ℕ) - k,
      Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.lt_succ_iff.mp i.is_lt))⟩
  have hmono : Monotone times :=
    levy_concat_grid_mono τ k e he_mono helast m lags hlags h0
  have hAll : iIndepFun
      (fun (i : Fin n) ω => X (times i.succ) ω - X (times i.castSucc) ω) P :=
    hX.indep_increments n times hmono
  let S : Finset (Fin n) := univ.map (Fin.castAddEmb m : Fin k ↪ Fin n)
  let T : Finset (Fin n) := univ.map (Fin.natAddEmb k : Fin m ↪ Fin n)
  have hST : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    rcases mem_map.mp hxS with ⟨j, _, rfl⟩
    rcases mem_map.mp hxT with ⟨j', _, hEq⟩
    -- castAddEmb m j has value < k; natAddEmb k j' has value ≥ k.
    have hval : ((Fin.castAddEmb m j : Fin n) : ℕ) = ((Fin.natAddEmb k j' : Fin n) : ℕ) :=
      congrArg Fin.val hEq.symm
    have hleft : ((Fin.castAddEmb m j : Fin n) : ℕ) = (j : ℕ) := by
      rfl
    have hright : ((Fin.natAddEmb k j' : Fin n) : ℕ) = k + (j' : ℕ) := by
      rfl
    have : (j : ℕ) = k + (j' : ℕ) := by
      rw [← hleft, hval, hright]
    omega
  have hIncMeas : ∀ i : Fin n,
      Measurable (fun ω => X (times i.succ) ω - X (times i.castSucc) ω) :=
    fun i => (hXmeas _).sub (hXmeas _)
  have hSplit := iIndepFun.indepFun_finset S T hST hAll hIncMeas
  exact levy_concat_inc_reindex P X τ k e helast m lags h0 hXmeas hSplit
