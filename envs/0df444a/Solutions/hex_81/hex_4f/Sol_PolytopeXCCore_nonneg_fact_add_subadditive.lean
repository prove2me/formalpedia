-- Prove2me | solution 1 for PolytopeXCCore.nonneg_fact_add_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:37:15.357812+00:00
-- url     : https://prove2.me/submissions/6afff151-de34-493d-a9a7-ec6ecb6c89a3

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S
import Theorems.hex_0b.hex_9f.Thm_PolytopeXCCore_sumFin_append

open PolytopeXCCore

theorem solution {I J : Type}
    (A B : I → J → Int) (r1 r2 : Nat)
    (hA : HasNonnegFact A r1) (hB : HasNonnegFact B r2) :
    HasNonnegFact (fun i j => A i j + B i j) (r1 + r2) := by
  rcases hA with ⟨U1, V1, hU1, hV1, hSA⟩
  rcases hB with ⟨U2, V2, hU2, hV2, hSB⟩
  let U : I → Fin (r1 + r2) → Int := fun i k =>
    if hk : k.val < r1 then U1 i ⟨k.val, hk⟩ else U2 i ⟨k.val - r1, by omega⟩
  let V : Fin (r1 + r2) → J → Int := fun k j =>
    if hk : k.val < r1 then V1 ⟨k.val, hk⟩ j else V2 ⟨k.val - r1, by omega⟩ j
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i k; dsimp only [U]; split; exact hU1 i _; exact hU2 i _
  · intro k j; dsimp only [V]; split; exact hV1 _ j; exact hV2 _ j
  · intro i j
    rw [sumFin_append]
    have h1 : sumFin (fun k : Fin r1 =>
        U i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ *
        V ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ j) =
        sumFin (fun k : Fin r1 => U1 i k * V1 k j) := by
      congr 1; funext k; dsimp only [U, V]; simp [k.isLt]
    have h2 : sumFin (fun k : Fin r2 =>
        U i ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ *
        V ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ j) =
        sumFin (fun k : Fin r2 => U2 i k * V2 k j) := by
      congr 1; funext k; dsimp only [U, V]
      have hnot : ¬ (r1 + k.val < r1) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨r1 + k.val - r1, by omega⟩ : Fin r2) = k := by
        apply Fin.ext; dsimp; omega
      rw [hsub]
    dsimp only
    rw [h1, h2, hSA i j, hSB i j]
