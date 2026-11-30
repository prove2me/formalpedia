-- Prove2me | solution 1 for ShiAuthentication.BA.ba_impossible_of_le_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:51:15.000302+00:00
-- url     : https://prove2.me/submissions/e55f516d-3055-4c98-adb5-e7c7ca3ab920

import Definitions.hex_9f.hex_12.Def_ShiAuthentication_BA_Execution

set_option autoImplicit false

namespace ShiAuthentication.BA.N12

open ShiAuthentication.BA

theorem derivable_mono {cap : ℕ → Prop} {K K' : Set Msg} (hK : K ⊆ K') {m : Msg}
    (h : Derivable cap K m) : Derivable cap K' m := by
  induction h with
  | known hm => exact .known (hK hm)
  | num k => exact .num k
  | key k => exact .key k
  | nil => exact .nil
  | cons _ _ iha ihb => exact .cons iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | body _ ih => exact .body ih
  | sign hc _ ih => exact .sign hc ih

/-- Evaluating an honest expression only produces derivable terms. -/
theorem derivable_eval {cap : ℕ → Prop} {K : Set Msg} {own : ℕ} (hown : cap own) {v : View}
    (hv : ∀ (r i : ℕ) (m : Msg), (v.getD r []).getD i none = some m → Derivable cap K m)
    (e : Expr) : Derivable cap K (Expr.eval own v e) := by
  induction e with
  | num k => exact .num k
  | key k => exact .key k
  | nil => exact .nil
  | cons a b iha ihb => exact .cons iha ihb
  | recv r i =>
    simp only [Expr.eval]
    cases h : (v.getD r []).getD i none with
    | none => exact .nil
    | some m => exact hv r i m h
  | fst a ih =>
    simp only [Expr.eval]
    split
    · rename_i x y h; rw [h] at ih; exact .fst ih
    · exact .nil
  | snd a ih =>
    simp only [Expr.eval]
    split
    · rename_i x y h; rw [h] at ih; exact .snd ih
    · exact .nil
  | body a ih =>
    simp only [Expr.eval]
    split
    · rename_i k m h; rw [h] at ih; exact .body ih
    · exact .nil
  | signOwn a ih => exact .sign hown ih

theorem viewAt_getD_some {n : ℕ} (tr : Trace n) (j : Fin n) (r r' i : ℕ) (m : Msg)
    (h : ((viewAt tr j r).getD r' []).getD i none = some m) :
    r' < r ∧ ∃ i' : Fin n, tr r' i' j = some m := by
  by_cases hr : r' < r
  · refine ⟨hr, ?_⟩
    by_cases hi : i < n
    · refine ⟨⟨i, hi⟩, ?_⟩
      simpa [viewAt, List.getD_eq_getElem?_getD, hr, hi] using h
    · simp [viewAt, List.getD_eq_getElem?_getD, hr, hi] at h
  · simp [viewAt, List.getD_eq_getElem?_getD, hr] at h

theorem viewAt_congr {n : ℕ} (tr tr' : Trace n) (j : Fin n) (r : ℕ)
    (h : ∀ r' < r, tr r' = tr' r') : viewAt tr j r = viewAt tr' j r := by
  unfold viewAt
  apply List.map_congr_left
  intro r' hr'
  rw [h r' (List.mem_range.1 hr')]

theorem honestMsg_congr {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (tr tr' : Trace n)
    (r : ℕ) (h : ∀ r' < r, tr r' = tr' r') (i j : Fin n) :
    honestMsg P s tr r i j = honestMsg P s tr' r i j := by
  unfold honestMsg; rw [viewAt_congr tr tr' i r h]

/-! ## The all-honest trace -/

def trOf {n : ℕ} (L : List (Fin n → Fin n → Option Msg)) : Trace n :=
  fun r => L.getD r (fun _ _ => none)

def rows {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) : ℕ → List (Fin n → Fin n → Option Msg)
  | 0 => []
  | r + 1 => rows P s r ++ [fun i j => honestMsg P s (trOf (rows P s r)) r i j]

def honestTrace {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) : Trace n :=
  fun r => (rows P s (r + 1)).getD r (fun _ _ => none)

theorem rows_length {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (r : ℕ) :
    (rows P s r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [rows, ih]

theorem rows_getD {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (r r' : ℕ) (hr : r' < r) :
    (rows P s r).getD r' (fun _ _ => none) = honestTrace P s r' := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
    · rw [← ih h]
      simp only [rows]
      rw [List.getD_append _ _ _ _ (by rw [rows_length]; exact h)]
    · subst h; rfl

theorem honestTrace_spec {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (r : ℕ) (i j : Fin n) :
    honestTrace P s r i j = honestMsg P s (honestTrace P s) r i j := by
  have h1 : honestTrace P s r = fun i j => honestMsg P s (trOf (rows P s r)) r i j := by
    simp only [honestTrace, rows]
    rw [List.getD_append_right _ _ _ _ (by rw [rows_length])]
    simp [rows_length]
  rw [h1]
  exact honestMsg_congr P s _ _ r (fun r' hr' => rows_getD P s r r' hr') i j

/-- A trace in which every party follows the protocol is an admissible execution for every fault
set: the adversary runs the corrupted parties' honest code with their own capabilities. -/
theorem isRun_of_allHonest {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (tr : Trace n)
    (hvk : Function.Injective s.vk) (htr : ∀ r i j, tr r i j = honestMsg P s tr r i j) :
    IsRun P s tr := by
  refine ⟨fun r i j _ => htr r i j, ?_⟩
  have key : ∀ r, ∀ i j : Fin n, ∀ m : Msg, tr r i j = some m →
      Derivable (advCap s) (advKnowledge s tr r) m := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro i j m hm
      by_cases hi : i ∈ s.F
      · rw [htr] at hm
        unfold honestMsg at hm
        cases he : (P.send (s.init i) (viewAt tr i r)).getD j.val none with
        | none => rw [he] at hm; simp at hm
        | some e =>
          rw [he] at hm
          simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          apply derivable_eval
          · intro h hh heq
            exact (show h ≠ i from fun e => hh (e ▸ hi)) (hvk heq)
          · intro r' i' m' hm'
            obtain ⟨hr', i'', h''⟩ := viewAt_getD_some tr i r r' i' m' hm'
            refine derivable_mono ?_ (ih r' hr' i'' i m' h'')
            rintro x ⟨r0, hr0, k, hk, l, hl⟩
            exact ⟨r0, by omega, k, hk, l, hl⟩
      · exact .known ⟨r, le_rfl, i, hi, j, hm⟩
  intro r i j _ _ m hm
  exact key r i j m hm

theorem outputs_of_decidedBy {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (tr : Trace n)
    (j : Fin n) (T : ℕ) (h : DecidedBy P s tr j T) : ∃ o, Outputs P s tr j o := by
  classical
  have hex : ∃ r, (P.decide (s.init j) (viewAt tr j r)).isSome := by
    obtain ⟨r, -, hr⟩ := h; exact ⟨r, hr⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  refine ⟨o, Nat.find hex, ho, fun r' hr' => ?_⟩
  have := Nat.find_min hex hr'
  simpa using this

theorem encNat_length_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  have hb : (Nat.bits k).length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le).2 (Nat.lt_two_pow_self)
  simp [encNat]
  omega

end ShiAuthentication.BA.N12

open ShiAuthentication.BA ShiAuthentication.BA.N12

theorem solution (n t : ℕ) (ht : t < n) (h2t : n ≤ 2 * t) (G : AuthGraph n)
    (mode : Knowledge) : ¬ BAPossible mode t G := by
  rintro ⟨P, T, hP⟩
  classical
  let vk : Fin n → ℕ := fun i => i.val
  have hvk : Function.Injective vk := fun a b h => Fin.ext h
  let b : Fin n → Bool := fun i => decide (t ≤ i.val)
  let κ : ℕ := 2 * n + 2 * t + 3
  let X : Finset (Fin n) := Finset.univ.filter (fun i => i.val < t)
  let Y : Finset (Fin n) := Finset.univ.filter (fun i => t ≤ i.val)
  let s : Finset (Fin n) → Setup n := fun F => baSetup mode G t vk b F 0 κ
  let tr := honestTrace P (s ∅)
  have hrun : ∀ F, IsRun P (s F) tr := fun F =>
    isRun_of_allHonest P (s F) tr hvk (fun r i j => honestTrace_spec P (s ∅) r i j)
  have henc : ∀ F, (s F).EncodingOK := by
    intro F
    refine ⟨by simp only [s, baSetup]; omega, ?_, ?_, ?_, ?_⟩
    · have := encNat_length_le n; simp only [s, baSetup]; omega
    · have := encNat_length_le t; simp only [s, baSetup]; omega
    · have := encNat_length_le 0; simp only [s, baSetup]; omega
    · intro i; have := encNat_length_le i.val; have := i.isLt; simp only [s, baSetup, vk]; omega
  have hXc : X.card ≤ t := by
    have : X.card ≤ (Finset.range t).card :=
      Finset.card_le_card_of_injOn (fun i => i.val)
        (fun i hi => by simpa [X] using hi) (fun a _ b _ h => Fin.ext h)
    simpa using this
  have hYc : Y.card ≤ t := by
    have : Y.card ≤ (Finset.Ico t n).card :=
      Finset.card_le_card_of_injOn (fun i => i.val)
        (fun i hi => by simp [Y] at hi; simp [hi, i.isLt]) (fun a _ b _ h => Fin.ext h)
    simp at this; omega
  have h0 : 0 < t := by omega
  let x0 : Fin n := ⟨0, by omega⟩
  let y0 : Fin n := ⟨t, ht⟩
  have hx0Y : x0 ∉ Y := by simp [Y, x0]; omega
  have hy0X : y0 ∉ X := by simp [X, y0]
  -- x0 outputs false (F = Y)
  obtain ⟨hTY, -, hVY⟩ := hP vk hvk b Y hYc 0 κ (henc Y) tr (hrun Y)
  obtain ⟨ox, hox⟩ := outputs_of_decidedBy P (s Y) tr x0 T (hTY x0 hx0Y)
  have hox' : ox = false := hVY false (fun j hj => by simp [Y] at hj; simp [b]; omega) x0 hx0Y ox hox
  obtain ⟨hTX, -, hVX⟩ := hP vk hvk b X hXc 0 κ (henc X) tr (hrun X)
  obtain ⟨oy, hoy⟩ := outputs_of_decidedBy P (s X) tr y0 T (hTX y0 hy0X)
  have hoy' : oy = true := hVX true (fun j hj => by simp [X] at hj; simp [b]; omega) y0 hy0X oy hoy
  obtain ⟨-, hA, -⟩ := hP vk hvk b ∅ (by simp) 0 κ (henc ∅) tr (hrun ∅)
  have := hA x0 y0 (by simp) (by simp) ox oy hox hoy
  rw [hox', hoy'] at this
  exact Bool.false_ne_true this
