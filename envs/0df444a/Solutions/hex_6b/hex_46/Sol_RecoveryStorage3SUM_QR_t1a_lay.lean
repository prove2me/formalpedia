-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1a_lay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:45.627265+00:00
-- url     : https://prove2.me/submissions/28066504-45cb-4b33-ba30-32760487c247

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false
namespace RS3_QT_lay

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem getD_flatMap {α β : Type} (l : List α) (f : α → List β) (d : β) :
    ∀ (j : ℕ) (hj : j < l.length) (x : ℕ), x < (f l[j]).length →
      (l.flatMap f).getD (((l.map (fun a => (f a).length)).take j).sum + x) d = (f l[j]).getD x d ∧
      ((l.map (fun a => (f a).length)).take j).sum + (f l[j]).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj x hx
    rcases j with _ | j
    · simp only [List.take_zero, List.sum_nil, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      simp only [List.getElem_cons_zero] at hx
      refine ⟨List.getD_append _ _ _ _ hx, by simp⟩
    · simp only [List.length_cons] at hj
      have hj' : j < l.length := by omega
      simp only [List.getElem_cons_succ] at hx ⊢
      obtain ⟨h1, h2⟩ := ih j hj' x hx
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons,
        List.length_append]
      refine ⟨?_, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (f a).length + ((l.map (fun a => (f a).length)).take j).sum + x - (f a).length =
        ((l.map (fun a => (f a).length)).take j).sum + x by omega]
      exact h1

def keys (K L : ℕ) : List (Fin K × Fin L) :=
  (List.finRange K).flatMap fun k => (List.finRange L).map fun i => (k, i)

theorem keys_length (K L : ℕ) : (keys K L).length = K * L := by
  simp [keys, List.length_flatMap, List.sum_replicate]

theorem flatMap_keys {β : Type} (K L : ℕ) (g : Fin K → Fin L → List β) :
    (List.finRange K).flatMap (fun k => (List.finRange L).flatMap (g k)) =
      (keys K L).flatMap (fun ki => g ki.1 ki.2) := by
  simp only [keys, List.flatMap_assoc, List.flatMap_map]

theorem map_keys {β : Type} (K L : ℕ) (g : Fin K × Fin L → β) :
    (keys K L).map g = (List.finRange K).flatMap (fun k => (List.finRange L).map fun i => g (k, i)) := by
  simp only [keys, List.map_flatMap, List.map_map]; rfl

section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

noncomputable def pentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((prt X runs j ki.1 ki.2).card : ℤ) :: (prt X runs j ki.1 ki.2).sort (· ≤ ·)
noncomputable def tentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((tbl X Rl runs dr j ki.1 ki.2).length : ℤ) :: tbl X Rl runs dr j ki.1 ki.2
noncomputable def blk (j : Fin X.JJ) : List ℤ :=
  [((runs j).1 : ℤ)] ++ (keys X.KK X.LL).flatMap (pentry X runs j) ++
    (keys X.KK X.LL).flatMap (tentry X Rl runs dr j)

theorem plens_eq (j : Fin X.JJ) :
    plens X runs j = (keys X.KK X.LL).map (fun ki => (pentry X runs j ki).length) := by
  rw [map_keys]; unfold plens pentry
  simp [Finset.length_sort, add_comm]

theorem tlens_eq (j : Fin X.JJ) :
    tlens X Rl runs dr j = (keys X.KK X.LL).map (fun ki => (tentry X Rl runs dr j ki).length) := by
  rw [map_keys]; unfold tlens tentry
  simp [add_comm]

theorem blk_length (j : Fin X.JJ) : (blk X Rl runs dr j).length = runLen X Rl runs dr j := by
  unfold blk runLen
  simp only [List.length_append, List.length_singleton, List.length_flatMap, plens_eq, tlens_eq]

theorem ws_ok (hst : X.st = .ok Rl runs dr) :
    X.ws = [2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ (Bsort X ++ (Rl ++ (List.finRange X.JJ).flatMap (blk X Rl runs dr))) := by
  unfold QCtx.ws
  rw [hst]
  simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
  congr 3
  unfold blk pentry tentry prt tbl
  congr 1; funext j
  rw [flatMap_keys, flatMap_keys]
  simp only [List.cons_append, List.nil_append]

theorem bsort_length : (Bsort X).length = X.bs.toFinset.card := Finset.length_sort _

theorem ws_run (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (x : ℕ)
    (hx : x < runLen X Rl runs dr j) :
    X.ws.getD (runStart X Rl runs dr j + x) 0 = (blk X Rl runs dr j).getD x 0 ∧
      runStart X Rl runs dr j + runLen X Rl runs dr j ≤ X.W := by
  have hl : (List.finRange X.JJ).map (fun a => (blk X Rl runs dr a).length) =
      (List.finRange X.JJ).map (runLen X Rl runs dr) := by
    congr 1; funext a; exact blk_length X Rl runs dr a
  have hj : (j : ℕ) < (List.finRange X.JJ).length := by simp
  have hfj : (List.finRange X.JJ)[(j : ℕ)] = j := by simp
  have H := getD_flatMap (List.finRange X.JJ) (blk X Rl runs dr) 0 j hj x
    (by rw [hfj, blk_length]; exact hx)
  rw [hl, hfj, blk_length] at H
  unfold QCtx.W
  rw [ws_ok X Rl runs dr hst]
  unfold runStart
  have hb := bsort_length X
  simp only [List.length_append, List.length_cons, List.length_nil, hb]
  constructor
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _
      (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil, hb]
    rw [← H.1]; congr 1; omega
  · have := H.2; omega

theorem plens_pos (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) : 1 ≤ (plens X runs j).getD u 0 := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  rw [plens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp [pentry]

theorem tlens_pos (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) :
    1 ≤ (tlens X Rl runs dr j).getD u 0 := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  rw [tlens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp [tentry]

theorem keys_get (K L : ℕ) (k : Fin K) (i : Fin L) (hu : (k : ℕ) * L + i < (keys K L).length) :
    (keys K L)[(k : ℕ) * L + i] = (k, i) := by
  have hk : (k : ℕ) < (List.finRange K).length := by simp
  have H := (getD_flatMap (List.finRange K) (fun k => (List.finRange L).map fun i => (k, i)) (k, i)
    k hk i (by simp)).1
  have hs : (((List.finRange K).map (fun a => ((List.finRange L).map fun i => (a, i)).length)).take
      (k : ℕ)).sum = (k : ℕ) * L := by
    simp [List.map_const', List.take_replicate, List.sum_replicate]
  rw [hs] at H
  rw [← List.getD_eq_getElem _ (k, i) hu]
  unfold keys; rw [H]; simp

theorem tab_at (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (x : ℕ)
    (hx : x < 1 + (tbl X Rl runs dr j k i).length) :
    X.ws.getD (tabStart X Rl runs dr j k i + x) 0 = (tentry X Rl runs dr j (k, i)).getD x 0 ∧
      tabStart X Rl runs dr j k i + (1 + (tbl X Rl runs dr j k i).length) ≤ X.W := by
  have hu : (k : ℕ) * X.LL + i < X.KK * X.LL := by
    have h1 := k.2; have h2 := i.2
    calc (k : ℕ) * X.LL + i < (k : ℕ) * X.LL + X.LL := by omega
      _ = ((k : ℕ) + 1) * X.LL := by ring
      _ ≤ X.KK * X.LL := Nat.mul_le_mul_right _ h1
  set u := (k : ℕ) * X.LL + i with hudef
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  have hkey : (keys X.KK X.LL)[u] = (k, i) := keys_get X.KK X.LL k i hk
  have htl : (tentry X Rl runs dr j (k, i)).length = 1 + (tbl X Rl runs dr j k i).length := by
    simp [tentry, add_comm]
  have H := getD_flatMap (keys X.KK X.LL) (tentry X Rl runs dr j) 0 u hk x
    (by rw [hkey, htl]; exact hx)
  rw [← tlens_eq, hkey, htl] at H
  have hPF : ((tlens X Rl runs dr j).take u).sum + (1 + (tbl X Rl runs dr j k i).length) ≤
      (tlens X Rl runs dr j).sum := by
    have := H.2; rw [List.length_flatMap, ← tlens_eq] at this; exact this
  have hrl : runLen X Rl runs dr j = 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum := rfl
  have hlen : 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take u).sum + x <
      runLen X Rl runs dr j := by omega
  obtain ⟨h1, h2⟩ := ws_run X Rl runs dr hst j _ hlen
  have hts : tabStart X Rl runs dr j k i = runStart X Rl runs dr j + 1 + (plens X runs j).sum +
    ((tlens X Rl runs dr j).take u).sum := rfl
  refine ⟨?_, by omega⟩
  rw [hts, show runStart X Rl runs dr j + 1 + (plens X runs j).sum +
    ((tlens X Rl runs dr j).take u).sum + x = runStart X Rl runs dr j + (1 + (plens X runs j).sum +
    ((tlens X Rl runs dr j).take u).sum + x) by ring, h1]
  unfold blk
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, List.length_singleton, List.length_flatMap, ← plens_eq]; omega)]
  simp only [List.length_append, List.length_singleton, List.length_flatMap, ← plens_eq]
  rw [show 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take u).sum + x -
    (1 + (plens X runs j).sum) = ((tlens X Rl runs dr j).take u).sum + x by omega]
  exact H.1

end okData

end RS3_QT_lay

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem solution (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ)
    (k : Fin X.KK) (i : Fin X.LL) :
    tabStart X Rl runs dr j k i + 1 + (tbl X Rl runs dr j k i).length ≤ X.W ∧
    X.ws.getD (tabStart X Rl runs dr j k i) 0 = (tbl X Rl runs dr j k i).length ∧
    ∀ z < (tbl X Rl runs dr j k i).length,
      X.ws.getD (tabStart X Rl runs dr j k i + 1 + z) 0 = (tbl X Rl runs dr j k i).getD z 0 := by
  have H0 := RS3_QT_lay.tab_at X Rl runs dr hst j k i 0 (by omega)
  refine ⟨by have := H0.2; omega, ?_, ?_⟩
  · rw [← Nat.add_zero (tabStart X Rl runs dr j k i), H0.1]; simp [RS3_QT_lay.tentry]
  · intro z hz
    have H := (RS3_QT_lay.tab_at X Rl runs dr hst j k i (z + 1) (by omega)).1
    rw [add_assoc, add_comm 1 z, H]; simp [RS3_QT_lay.tentry]
