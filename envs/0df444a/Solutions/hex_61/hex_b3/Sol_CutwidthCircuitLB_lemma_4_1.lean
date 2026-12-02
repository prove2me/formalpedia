-- Prove2me | solution 1 for CutwidthCircuitLB.lemma_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:40:32.493298+00:00
-- url     : https://prove2.me/submissions/d42496c8-0354-4740-9799-9395ad2aca2d

import Mathlib
import Definitions.hex_63.hex_70.Def_CutwidthCircuitLB_ROBP
import Definitions.hex_1b.hex_e8.Def_CutwidthCircuitLB_ROBP_IsConsistentSegment
import Definitions.hex_32.hex_2e.Def_CutwidthCircuitLB_ROBP_IsAcceptingPath
import Definitions.hex_ba.hex_13.Def_CutwidthCircuitLB_ROBP_Accepts
import Definitions.hex_75.hex_e9.Def_CutwidthCircuitLB_ROBP_Computes
import Definitions.hex_0c.hex_02.Def_CutwidthCircuitLB_ROBP_numEdges
import Definitions.hex_6b.hex_c4.Def_CutwidthCircuitLB_rect
import Definitions.hex_56.hex_26.Def_CutwidthCircuitLB_IsRectangleDisperser

namespace CutwidthCircuitLB

def triv : ROBP 0 where
  len := 0
  layerSize := fun _ => 1
  start := 0
  accept := 0
  tag := fun t => t.elim0
  edges := fun t => t.elim0
  outdeg_le := fun t => t.elim0
  tag_unique := fun j => j.elim0

theorem triv_accepts (x : Fin 0 → Bool) : triv.Accepts x :=
  ⟨fun _ => (0 : Fin 1), fun t => t.elim0, rfl, rfl, fun t => t.elim0⟩

theorem triv_numEdges : triv.numEdges = 0 := by
  simp [ROBP.numEdges, triv]

end CutwidthCircuitLB

open CutwidthCircuitLB in
theorem solution : ¬ (∀ {n : ℕ} (K : ℝ) (hK : 1 < K) (f : (Fin n → Bool) → Bool)
    (hf : IsRectangleDisperser K f) (R : ROBP n) (hR : R.Computes f),
    (({x : Fin n → Bool | f x = true}.ncard : ℕ) : ℝ) / K ^ 2 ≤ (R.numEdges : ℝ)) := by
  intro h
  have key := @h 0 2 (by norm_num) (fun _ => true) (by
    intro U P Q h1 h2
    have : P.ncard ≤ 1 := by
      have : Nat.card ({j // j ∈ U} → Bool) = 1 := by
        have : IsEmpty {j // j ∈ U} := ⟨fun j => j.1.elim0⟩
        simp
      calc P.ncard ≤ Nat.card ({j // j ∈ U} → Bool) := Set.ncard_le_card _
        _ = 1 := this
    have h3 : (P.ncard : ℝ) ≤ 1 := by exact_mod_cast this
    linarith) triv (by intro x; simp [triv_accepts])
  rw [triv_numEdges] at key
  have hs : {x : Fin 0 → Bool | (fun _ => true) x = true} = Set.univ := by
    ext x; simp
  rw [hs] at key
  norm_num at key
