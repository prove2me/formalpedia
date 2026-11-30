-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.encCut_inj
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:43:10.516057+00:00
-- url     : https://prove2.me/submissions/7cb9f1c4-a111-4f2a-ac84-863334e8b979

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

open NetworkEquilibriumCLS.LinearNash LinearChoresCLS.Codec

private def natsOfND2 : List Bool → List ℕ × List Bool := listOf natVal natRest
private def nrowsOfND2 : List Bool → List (List ℕ) × List Bool :=
  listOf (fun u => (natsOfND2 u).1) (fun u => (natsOfND2 u).2)

private theorem natsOfND2_spec (xs : List ℕ) (r : List Bool) :
    natsOfND2 (encList encNat xs ++ r) = (xs, r) :=
  listOf_spec natVal natRest encNat (fun n => by simp [encNat]) natVal_spec natRest_spec xs r

private theorem nrowsOfND2_spec (xs : List (List ℕ)) (r : List Bool) :
    nrowsOfND2 (encList (encList encNat) xs ++ r) = (xs, r) :=
  listOf_spec _ _ _ (lnList_ne _) (fun b r => by simp [natsOfND2_spec])
    (fun b r => by simp [natsOfND2_spec]) xs r

private theorem rowsND2 {n : ℕ} (w : Fin n → Fin n → ℕ) :
    natVal (encCut w) = n ∧
      (nrowsOfND2 (natRest (encCut w))).1 = List.ofFn fun i => List.ofFn (w i) := by
  unfold encCut
  refine ⟨natVal_spec _ _, ?_⟩
  rw [natRest_spec, ← List.append_nil (encList _ _), nrowsOfND2_spec]

theorem solution {n n' : ℕ} (w : Fin n → Fin n → ℕ) (w' : Fin n' → Fin n' → ℕ)
    (h : NetworkEquilibriumCLS.LinearNash.encCut w = NetworkEquilibriumCLS.LinearNash.encCut w') :
    n = n' ∧ HEq w w' := by
  have a := rowsND2 w
  have b := rowsND2 w'
  rw [← h] at b
  obtain rfl : n' = n := b.1.symm.trans a.1
  refine ⟨rfl, heq_of_eq ?_⟩
  have hw0 := List.ofFn_injective (a.2.symm.trans b.2)
  exact funext fun i => List.ofFn_injective (congrFun hw0 i)
