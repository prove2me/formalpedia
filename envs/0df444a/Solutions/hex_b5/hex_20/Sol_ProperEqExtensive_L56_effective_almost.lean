-- Prove2me | solution 1 for ProperEqExtensive.L56.effective_almost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:37:59.294293+00:00
-- url     : https://prove2.me/submissions/20c57ab2-0641-4608-9695-ba955f6a6b8f

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_86.hex_e7.Thm_ProperEqExtensive_L56_effective_circuit

-- ===== Solutions/EFA/A.lean =====

namespace ProperEqExtensive.EFA

open ProperEqExtensive

def stepF (inp : ℕ → ℝ) : List ℝ → Gate → List ℝ := fun vals g => vals ++ [g.eval inp vals]

lemma values_eq (C : Circuit) (inp : ℕ → ℝ) : C.values inp = C.gates.foldl (stepF inp) [] := rfl

lemma foldl_length (inp : ℕ → ℝ) (ex : List Gate) :
    ∀ init : List ℝ, (ex.foldl (stepF inp) init).length = init.length + ex.length := by
  induction ex with
  | nil => intro init; simp
  | cons g ex ih => intro init; rw [List.foldl_cons, ih]; simp [stepF]; omega

/-- Replace the input gate `0` by the constant `ε`. -/
def fixIn (ε : ℚ) : Gate → Gate
  | .input 0 => .const ε
  | g => g

lemma eval_fixIn (ε : ℚ) (inp : ℕ → ℝ) (prev : List ℝ) (g : Gate) :
    (fixIn ε g).eval inp prev = g.eval (Function.update inp 0 (ε : ℝ)) prev := by
  cases g with
  | input k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [fixIn, Gate.eval]
    · have : fixIn ε (.input k) = .input k := by
        cases k with
        | zero => omega
        | succ k => rfl
      rw [this]; simp [Gate.eval, Function.update_of_ne (by omega : k ≠ 0)]
  | _ => rfl

lemma foldl_fixIn (ε : ℚ) (inp : ℕ → ℝ) (gs : List Gate) :
    ∀ V, (gs.map (fixIn ε)).foldl (stepF inp) V =
      gs.foldl (stepF (Function.update inp 0 (ε : ℝ))) V := by
  induction gs with
  | nil => intro V; rfl
  | cons g gs ih =>
    intro V
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]; congr 1; simp [stepF, eval_fixIn]

/-- The clamp block for output `o`, placed at base index `b`. -/
def blk (n : ℕ) (outF : ℕ) (b o : ℕ) : List Gate :=
  [.input (1 + n + o), .add b b, .const 1, .sub (b + 1) (b + 2), .input 0, .min (b + 3) (b + 4),
    .const 0, .sub (b + 6) (b + 4), .max (b + 5) (b + 7), .add outF (b + 8)]

/-- All blocks. -/
def blocks (F : Circuit) (n : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 => blocks F n k ++ blk n (F.outs.getD k 0) (F.gates.length + 10 * k) k

/-- The circuit `H(e, x, z)`: outputs `F_ε(x) + clamp_e(2z-1)` and `z`. -/
def H (F : Circuit) (n : ℕ) (ε : ℚ) : Circuit :=
  ⟨1 + 2 * n, F.gates.map (fixIn ε) ++ blocks F n n,
    (List.range n).map (fun o => F.gates.length + 10 * o + 9) ++
      (List.range n).map (fun o => F.gates.length + 10 * o)⟩

lemma blocks_length (F : Circuit) (n k : ℕ) : (blocks F n k).length = 10 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks, ih, blk]; ring

/-- The clamp `max(min(t, e), -e)`. -/
noncomputable def clampE (e t : ℝ) : ℝ := max (min t e) (0 - e)

lemma blk_vals (n outF : ℕ) (o : ℕ) (inp : ℕ → ℝ) (V : List ℝ) (hoV : outF < V.length) :
    (blk n outF V.length o).foldl (stepF inp) V =
      V ++ [inp (1 + n + o), inp (1 + n + o) + inp (1 + n + o), 1,
        inp (1 + n + o) + inp (1 + n + o) - 1, inp 0, min (inp (1 + n + o) + inp (1 + n + o) - 1) (inp 0),
        0, 0 - inp 0, clampE (inp 0) (inp (1 + n + o) + inp (1 + n + o) - 1),
        V.getD outF 0 + clampE (inp 0) (inp (1 + n + o) + inp (1 + n + o) - 1)] := by
  simp only [blk, List.foldl_cons, List.foldl_nil, stepF, Gate.eval, clampE]
  simp [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hoV]

/-- Values after the blocks. -/
lemma blocks_vals (F : Circuit) (n : ℕ) (inp : ℕ → ℝ) (V : List ℝ) (hV : V.length = F.gates.length)
    (hout : ∀ o, o < n → F.outs.getD o 0 < F.gates.length) :
    ∀ k, k ≤ n →
      ((blocks F n k).foldl (stepF inp) V).length = F.gates.length + 10 * k ∧
      (∀ i, i < F.gates.length → ((blocks F n k).foldl (stepF inp) V).getD i 0 = V.getD i 0) ∧
      ∀ o, o < k →
        ((blocks F n k).foldl (stepF inp) V).getD (F.gates.length + 10 * o) 0 = inp (1 + n + o) ∧
        ((blocks F n k).foldl (stepF inp) V).getD (F.gates.length + 10 * o + 9) 0 =
          V.getD (F.outs.getD o 0) 0 + clampE (inp 0) (inp (1 + n + o) + inp (1 + n + o) - 1) := by
  intro k
  induction k with
  | zero => intro _; simp [blocks, hV]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set W := (blocks F n k).foldl (stepF inp) V with hW
    have hfold : (blocks F n (k + 1)).foldl (stepF inp) V =
        (blk n (F.outs.getD k 0) W.length k).foldl (stepF inp) W := by
      simp only [blocks, List.foldl_append, ← hW, h1]
    have hk' := hout k (by omega)
    rw [hfold, blk_vals _ _ _ _ _ (by rw [h1]; omega)]
    have hgetL : ∀ i, i < W.length → ∀ (T : List ℝ), (W ++ T).getD i 0 = W.getD i 0 := by
      intro i hi T
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
    refine ⟨by simp [h1]; ring, fun i hi => ?_, fun o ho => ?_⟩
    · rw [hgetL i (by omega), h2 i hi]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
      · rw [hgetL _ (by omega), hgetL _ (by omega)]
        exact h3 o ho
      · constructor
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [h1]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp only [h1, show F.gates.length + 10 * o + 9 - (F.gates.length + 10 * o) = 9 by omega]
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [h2 _ hk']

lemma H_values (F : Circuit) (n : ℕ) (ε : ℚ) (inp : ℕ → ℝ)
    (hout : ∀ o, o < n → F.outs.getD o 0 < F.gates.length) :
    ((H F n ε).values inp).length = F.gates.length + 10 * n ∧
    ∀ o, o < n →
      ((H F n ε).values inp).getD (F.gates.length + 10 * o) 0 = inp (1 + n + o) ∧
      ((H F n ε).values inp).getD (F.gates.length + 10 * o + 9) 0 =
        F.outVal (Function.update inp 0 (ε : ℝ)) o +
          clampE (inp 0) (inp (1 + n + o) + inp (1 + n + o) - 1) := by
  have hV : (F.gates.foldl (stepF (Function.update inp 0 (ε : ℝ))) []).length = F.gates.length := by
    rw [foldl_length]; simp
  have key : (H F n ε).gates.foldl (stepF inp) [] =
      (blocks F n n).foldl (stepF inp) (F.gates.foldl (stepF (Function.update inp 0 (ε : ℝ))) []) := by
    show (F.gates.map (fixIn ε) ++ blocks F n n).foldl (stepF inp) [] = _
    rw [List.foldl_append, foldl_fixIn]
  rw [values_eq, key]
  obtain ⟨h1, -, h3⟩ := blocks_vals F n inp _ hV hout n le_rfl
  refine ⟨h1, fun o ho => ⟨(h3 o ho).1, ?_⟩⟩
  rw [(h3 o ho).2]
  rfl

lemma blocks_get (F : Circuit) (n : ℕ) : ∀ k o t, o < k → t < 10 →
    (blocks F n k)[10 * o + t]? = (blk n (F.outs.getD o 0) (F.gates.length + 10 * o) o)[t]? := by
  intro k
  induction k with
  | zero => intro o t ho; omega
  | succ k ih =>
    intro o t ho ht
    simp only [blocks]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
    · rw [List.getElem?_append_left (by rw [blocks_length]; omega)]
      exact ih o t ho ht
    · rw [List.getElem?_append_right (by rw [blocks_length]; omega), blocks_length]
      congr 1; omega

lemma H_wf (F : Circuit) (n : ℕ) (ε : ℚ) (hF : F.HasShape (1 + n) n) :
    (H F n ε).HasShape (1 + 2 * n) (2 * n) := by
  obtain ⟨⟨hg, ho⟩, hnIn, hlen⟩ := hF
  refine ⟨⟨fun i hi => ?_, fun o hmem => ?_⟩, rfl, by simp [H]; ring⟩
  · simp only [H] at hi ⊢
    by_cases hL : i < F.gates.length
    · rw [List.getElem_append_left (by simpa using hL)]
      rw [List.getElem_map]
      obtain ⟨hgi1, hgi2⟩ := hg i hL
      constructor
      · intro k hk
        cases hgi : F.gates[i] with
        | input k' =>
          rw [hgi] at hk
          rcases Nat.eq_zero_or_pos k' with rfl | hk'
          · simp [fixIn] at hk
          · have : fixIn ε (.input k') = .input k' := by
              cases k' with
              | zero => omega
              | succ k' => rfl
            rw [this] at hk; have h5 := hgi1 k' hgi; injection hk with hk; omega
        | _ => rw [hgi] at hk; simp [fixIn] at hk
      · intro a ha
        cases hgi : F.gates[i] with
        | input k' =>
          rw [hgi] at ha
          rcases Nat.eq_zero_or_pos k' with rfl | hk'
          · simp [fixIn, Gate.args] at ha
          · have : fixIn ε (.input k') = .input k' := by
              cases k' with
              | zero => omega
              | succ k' => rfl
            rw [this] at ha; simp [Gate.args] at ha
        | _ => rw [hgi] at ha; simp only [fixIn] at ha; exact hgi2 a (by rw [hgi]; exact ha)
    · have hO : ∀ o, o < n → F.outs.getD o 0 < F.gates.length := by
        intro o ho'
        have : o < F.outs.length := by omega
        rw [List.getD_eq_getElem _ _ this]; exact ho _ (List.getElem_mem this)
      have hi' : i - F.gates.length < 10 * n := by simp [blocks_length] at hi; omega
      obtain ⟨o, t, ht, hjot⟩ : ∃ o t, t < 10 ∧ i - F.gates.length = 10 * o + t :=
        ⟨(i - F.gates.length) / 10, (i - F.gates.length) % 10, Nat.mod_lt _ (by norm_num),
          (Nat.div_add_mod _ 10).symm⟩
      have hon : o < n := by omega
      have hget : (F.gates.map (fixIn ε) ++ blocks F n n)[i]? =
          (blk n (F.outs.getD o 0) (F.gates.length + 10 * o) o)[t]? := by
        rw [List.getElem?_append_right (by simpa using hL), List.length_map, hjot]
        exact blocks_get F n n o t hon ht
      have hlt : t < (blk n (F.outs.getD o 0) (F.gates.length + 10 * o) o).length := by
        simp [blk]; omega
      have hg' : (F.gates.map (fixIn ε) ++ blocks F n n)[i] =
          (blk n (F.outs.getD o 0) (F.gates.length + 10 * o) o)[t] := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hget]
      rw [hg']
      have hiv : i = F.gates.length + 10 * o + t := by omega
      have hOo := hO o hon
      rw [List.getD_eq_getElem?_getD] at hOo
      interval_cases t <;> simp [blk, Gate.args] <;> omega
  · simp only [H, List.mem_append, List.mem_map, List.mem_range] at hmem
    simp only [H, List.length_append, List.length_map, blocks_length]
    rcases hmem with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> omega

end ProperEqExtensive.EFA


-- ===== Solutions/EFA/B.lean =====

namespace ProperEqExtensive.EFA

open ProperEqExtensive

lemma encNat_len (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, ← Nat.size_eq_bits_len]; ring

lemma encNat_len_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  rw [encNat_len]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega

lemma encList_len {α : Type} (e : α → List Bool) (l : List α) :
    (encList e l).length = (l.map (fun a => (e a).length + 1)).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList] at ih ⊢; omega

lemma encList_le {α : Type} (e : α → List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    rw [encList_len] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith

lemma encList_append {α : Type} (e : α → List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length + 1 = (encList e l₁).length + (encList e l₂).length := by
  simp [encList_len]; omega

lemma encList_cons_len {α : Type} (e : α → List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = (e a).length + 1 + (encList e l).length := by
  simp [encList]; omega

lemma encList_map_le {α : Type} (e e' : α → List Bool) (f : α → α) (l : List α) (A : ℕ)
    (h : ∀ a ∈ l, (e (f a)).length ≤ (e' a).length + A) :
    (encList e (l.map f)).length ≤ (encList e' l).length + l.length * A := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    rw [List.map_cons, encList_cons_len, encList_cons_len]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons, Nat.succ_mul]
    omega

lemma encGate_fixIn (ε : ℚ) (g : Gate) :
    (encGate (fixIn ε g)).length ≤ (encGate g).length + (encRat ε).length + 1 := by
  cases g with
  | input k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [fixIn, encGate, encNat_len]; omega
    · have : fixIn ε (.input k) = .input k := by
        cases k with
        | zero => omega
        | succ k => rfl
      rw [this]; omega
  | _ => simp only [fixIn]; omega

lemma len_le_encList {α : Type} (e : α → List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList] at ih ⊢; omega

lemma blk_enc (n outF b o B : ℕ) (hB1 : 1 + n + o ≤ B) (hB2 : outF ≤ B) (hB3 : b + 8 ≤ B) :
    ∀ g ∈ blk n outF b o, (encGate g).length ≤ 4 * B + 15 := by
  intro g hg
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hg
  have := encNat_len_le (0)
  have := encNat_len_le (1)
  have := encNat_len_le (2)
  have := encNat_len_le (3)
  have := encNat_len_le (4)
  have := encNat_len_le (5)
  have := encNat_len_le (6)
  have := encNat_len_le (1 + n + o)
  have := encNat_len_le (b)
  have := encNat_len_le (b + 1)
  have := encNat_len_le (b + 2)
  have := encNat_len_le (b + 3)
  have := encNat_len_le (b + 4)
  have := encNat_len_le (b + 5)
  have := encNat_len_le (b + 6)
  have := encNat_len_le (b + 7)
  have := encNat_len_le (b + 8)
  have := encNat_len_le (outF)
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [encGate, List.length_append, encRat, encInt, List.length_cons, Rat.num_one,
      Rat.den_one, Rat.num_zero, Rat.den_zero, Int.natAbs_one, Int.natAbs_zero] <;>
    omega

lemma mem_blocks (F : Circuit) (n : ℕ) : ∀ k g, g ∈ blocks F n k →
    ∃ o, o < k ∧ g ∈ blk n (F.outs.getD o 0) (F.gates.length + 10 * o) o := by
  intro k
  induction k with
  | zero => intro g hg; simp [blocks] at hg
  | succ k ih =>
    intro g hg
    simp only [blocks, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨o, ho, h⟩ := ih g hg; exact ⟨o, by omega, h⟩
    · exact ⟨k, by omega, hg⟩

lemma H_enc (F : Circuit) (n : ℕ) (ε : ℚ) (hF : F.HasShape (1 + n) n) :
    (encCircuit (H F n ε)).length ≤
      1000 * ((encCircuit F).length + (encRat ε).length + 1) ^ 2 := by
  obtain ⟨⟨hg, ho⟩, hnIn, hlen⟩ := hF
  set m := F.gates.length with hm
  set LF := (encCircuit F).length with hLF
  set Le := (encRat ε).length with hLe
  have hmL : m ≤ LF := by
    have := len_le_encList encGate F.gates
    simp only [hLF, encCircuit, List.length_append]; omega
  have hnL : n ≤ LF := by
    have := len_le_encList encNat F.outs
    simp only [hLF, encCircuit, List.length_append]; omega
  have hGL : (encList encGate F.gates).length ≤ LF := by
    simp only [hLF, encCircuit, List.length_append]; omega
  have hO : ∀ o, o < n → F.outs.getD o 0 < m := by
    intro o ho'
    have : o < F.outs.length := by omega
    rw [List.getD_eq_getElem _ _ this]; exact ho _ (List.getElem_mem this)
  set B := m + 10 * n + 9 with hB
  -- three parts
  have p1 : (encNat (1 + 2 * n)).length ≤ 4 * n + 3 := by
    have := encNat_len_le (1 + 2 * n); omega
  have p2a : (encList encGate (F.gates.map (fixIn ε))).length ≤ LF + m * (Le + 1) := by
    have := encList_map_le encGate encGate (fixIn ε) F.gates (Le + 1)
      (fun g _ => by have := encGate_fixIn ε g; omega)
    rw [← hm] at this
    omega
  have p2b : (encList encGate (blocks F n n)).length ≤ (10 * n) * (4 * B + 16) + 1 := by
    have := encList_le encGate (blocks F n n) (4 * B + 15) (fun g hg' => by
      obtain ⟨o, ho', hgo⟩ := mem_blocks F n n g hg'
      have := hO o ho'
      exact blk_enc n _ _ o B (by omega) (by omega) (by omega) g hgo)
    rw [blocks_length] at this; exact this
  have p3 : (encList encNat ((List.range n).map (fun o => m + 10 * o + 9) ++
      (List.range n).map (fun o => m + 10 * o))).length ≤ (2 * n) * (2 * B + 2) + 1 := by
    have := encList_le encNat ((List.range n).map (fun o => m + 10 * o + 9) ++
      (List.range n).map (fun o => m + 10 * o)) (2 * B + 1) (fun a ha => by
        simp only [List.mem_append, List.mem_map, List.mem_range] at ha
        have := encNat_len_le a
        rcases ha with ⟨o, ho', rfl⟩ | ⟨o, ho', rfl⟩ <;> omega)
    simp only [List.length_append, List.length_map, List.length_range] at this
    calc _ ≤ (n + n) * (2 * B + 1 + 1) + 1 := this
      _ = _ := by ring
  have p2 := encList_append encGate (F.gates.map (fixIn ε)) (blocks F n n)
  have hsplit : (encCircuit (H F n ε)).length =
      (encNat (1 + 2 * n)).length + (encList encGate (F.gates.map (fixIn ε) ++ blocks F n n)).length +
      (encList encNat ((List.range n).map (fun o => m + 10 * o + 9) ++
        (List.range n).map (fun o => m + 10 * o))).length := by
    simp [encCircuit, H, hm]; ring
  rw [hsplit]
  have hX : LF + 1 ≤ LF + Le + 1 := by omega
  nlinarith [Nat.zero_le Le, Nat.zero_le LF, Nat.mul_le_mul hmL (le_refl (Le + 1)),
    Nat.mul_le_mul hnL hnL, Nat.mul_le_mul hnL hmL]

end ProperEqExtensive.EFA


-- ===== Solutions/EFA/C.lean =====

namespace ProperEqExtensive.EFA

open ProperEqExtensive Filter Topology

lemma foldl_congr (N : ℕ) (inp inp' : ℕ → ℝ) (hagree : ∀ k, k < N → inp k = inp' k) :
    ∀ (gs : List Gate), (∀ g ∈ gs, ∀ k, g = Gate.input k → k < N) →
      ∀ V, gs.foldl (stepF inp) V = gs.foldl (stepF inp') V := by
  intro gs
  induction gs with
  | nil => intro _ V; rfl
  | cons g gs ih =>
    intro hgs V
    simp only [List.foldl_cons]
    have hg : g.eval inp V = g.eval inp' V := by
      cases g with
      | input k => exact hagree k (hgs _ List.mem_cons_self k rfl)
      | _ => rfl
    rw [show stepF inp V g = stepF inp' V g by simp [stepF, hg]]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _

lemma outVal_congr (C : Circuit) (hwf : C.WellFormed) (inp inp' : ℕ → ℝ)
    (hagree : ∀ k, k < C.nIn → inp k = inp' k) (o : ℕ) : C.outVal inp o = C.outVal inp' o := by
  unfold Circuit.outVal
  rw [values_eq, values_eq, foldl_congr C.nIn inp inp' hagree]
  intro g hg k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  exact (hwf.1 i hi).1 k hk

lemma foldl_cont {X : Type} [TopologicalSpace X] (f : X → ℕ → ℝ) (hf : ∀ k, Continuous fun x => f x k) :
    ∀ (gs : List Gate) (V : X → List ℝ) (ℓ : ℕ), (∀ x, (V x).length = ℓ) →
      (∀ j, Continuous fun x => (V x).getD j 0) →
      ∀ j, Continuous fun x => (gs.foldl (stepF (f x)) (V x)).getD j 0 := by
  intro gs
  induction gs with
  | nil => intro V ℓ _ hV j; simpa using hV j
  | cons g gs ih =>
    intro V ℓ hlen hV
    simp only [List.foldl_cons]
    apply ih (fun x => stepF (f x) (V x) g) (ℓ + 1)
    · intro x; simp [stepF, hlen x]
    · intro j
      have hev : Continuous fun x => g.eval (f x) (V x) := by
        cases g with
        | input k => exact hf k
        | const q => exact continuous_const
        | add a b => exact (hV a).add (hV b)
        | sub a b => exact (hV a).sub (hV b)
        | mul a b => exact (hV a).mul (hV b)
        | max a b => exact (hV a).max (hV b)
        | min a b => exact (hV a).min (hV b)
      have heq : (fun x => (stepF (f x) (V x) g).getD j 0) = fun x =>
          if j < ℓ then (V x).getD j 0 else if j = ℓ then g.eval (f x) (V x) else 0 := by
        funext x
        simp only [stepF, List.getD_eq_getElem?_getD]
        split_ifs with h1 h2
        · rw [List.getElem?_append_left (by rw [hlen x]; exact h1)]
        · subst h2; rw [List.getElem?_append_right (by rw [hlen x])]; simp [hlen x]
        · rw [List.getElem?_append_right (by rw [hlen x]; omega),
            List.getElem?_eq_none (by simp [hlen x]; omega)]
          rfl
      rw [heq]
      split_ifs
      · exact hV j
      · exact hev
      · exact continuous_const

lemma outVal_cont {X : Type} [TopologicalSpace X] (C : Circuit) (f : X → ℕ → ℝ)
    (hf : ∀ k, Continuous fun x => f x k) (o : ℕ) : Continuous fun x => C.outVal (f x) o := by
  unfold Circuit.outVal
  simp only [values_eq]
  exact foldl_cont f hf C.gates (fun _ => []) 0 (fun _ => rfl) (fun j => by simpa using continuous_const) _

noncomputable def inpOf {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℕ → ℝ := fun k =>
  if k = 0 then ε else if h : k - 1 < n then x ⟨k - 1, h⟩ else 0

lemma inpOf_cont {n : ℕ} (ε : ℝ) (k : ℕ) : Continuous fun x : Fin n → ℝ => inpOf ε x k := by
  unfold inpOf
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

lemma clampE_abs (e t : ℝ) (he : 0 ≤ e) : |clampE e t| ≤ e := by
  unfold clampE; rw [abs_le]; constructor
  · simp
  · simp [he]

lemma clampE_id (e t : ℝ) (ht : |t| ≤ e) : clampE e t = t := by
  unfold clampE; rw [abs_le] at ht
  rw [min_eq_left ht.2, max_eq_left (by linarith)]

lemma hout_of (F : Circuit) (n : ℕ) (hF : F.HasShape (1 + n) n) :
    ∀ o, o < n → F.outs.getD o 0 < F.gates.length := by
  intro o ho'
  have : o < F.outs.length := by rw [hF.2.2]; exact ho'
  rw [List.getD_eq_getElem _ _ this]; exact hF.1.2 _ (List.getElem_mem this)

lemma H_outLo (F : Circuit) (n : ℕ) (ε : ℚ) (hF : F.HasShape (1 + n) n) (inp : ℕ → ℝ)
    (o : ℕ) (ho : o < n) :
    (H F n ε).outVal inp o = F.outVal (Function.update inp 0 (ε : ℝ)) o +
      clampE (inp 0) (inp (1 + n + o) + inp (1 + n + o) - 1) := by
  obtain ⟨-, h⟩ := H_values F n ε inp (hout_of F n hF)
  unfold Circuit.outVal
  have hg : (H F n ε).outs.getD o 0 = F.gates.length + 10 * o + 9 := by
    simp only [H]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using ho)]
    simp [ho]
  rw [hg]
  exact (h o ho).2

lemma H_outHi (F : Circuit) (n : ℕ) (ε : ℚ) (hF : F.HasShape (1 + n) n) (inp : ℕ → ℝ)
    (o : ℕ) (ho : o < n) : (H F n ε).outVal inp (n + o) = inp (1 + n + o) := by
  obtain ⟨-, h⟩ := H_values F n ε inp (hout_of F n hF)
  unfold Circuit.outVal
  have hg : (H F n ε).outs.getD (n + o) 0 = F.gates.length + 10 * o := by
    simp only [H]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [ho]
  rw [hg]
  exact (h o ho).1

lemma theta_anti (a b : ℕ) (h : a ≤ b) :
    (1 / 2 : ℝ) ^ (2 ^ b) ≤ (1 / 2 : ℝ) ^ (2 ^ a) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

lemma arith2 (c0 L LH : ℕ) (hL : 1 ≤ L) (hLH : LH ≤ 4004 * L ^ 2) :
    LH ^ c0 + c0 ≤ L ^ (2 * c0 + 4004 ^ c0) + (2 * c0 + 4004 ^ c0) := by
  set X := 4004 ^ c0
  have h1 : LH ^ c0 ≤ X * L ^ (2 * c0) := by
    calc LH ^ c0 ≤ (4004 * L ^ 2) ^ c0 := Nat.pow_le_pow_left hLH _
      _ = X * L ^ (2 * c0) := by rw [mul_pow, ← pow_mul]
  have h2 : X * L ^ (2 * c0) ≤ L ^ (2 * c0 + X) + X := by
    rcases Nat.eq_or_lt_of_le hL with h | h
    · subst h; simp
    · rw [pow_add]
      have : X ≤ L ^ X := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h _)
      calc X * L ^ (2 * c0) ≤ L ^ X * L ^ (2 * c0) := Nat.mul_le_mul_right _ this
        _ = L ^ (2 * c0) * L ^ X := by ring
        _ ≤ _ := Nat.le_add_right _ _
  omega

lemma arith1 (c0 L : ℕ) (hL : 1 ≤ L) :
    L ^ c0 + c0 ≤ L ^ (2 * c0 + 4004 ^ c0) + (2 * c0 + 4004 ^ c0) := by
  have h0 : c0 ≤ 2 * c0 + 4004 ^ c0 := le_add_right (by omega)
  exact Nat.add_le_add (Nat.pow_le_pow_right hL h0) h0

end ProperEqExtensive.EFA


-- ===== Solutions/EFA/D.lean =====

namespace ProperEqExtensive.EFA

open ProperEqExtensive Filter Topology

lemma coord_lt (N : ℕ) (a b : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (h : ∑ k ∈ Finset.range N, (a k - b k) ^ 2 < η ^ 2) (i : ℕ) (hi : i < N) :
    |a i - b i| < η := by
  apply abs_lt_of_sq_lt_sq _ hη.le
  refine lt_of_le_of_lt ?_ h
  exact Finset.single_le_sum (f := fun k => (a k - b k) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 hi)

lemma agree_inpOf (F : Circuit) (n : ℕ) (hF : F.HasShape (1 + n) n) (ε : ℝ) (U : ℕ → ℝ) (o : ℕ) :
    F.outVal (Function.update U 0 ε) o = F.outVal (inpOf ε (fun i : Fin n => U (1 + i))) o := by
  apply outVal_congr F hF.1
  intro k hk
  rw [hF.2.1] at hk
  simp only [inpOf]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [Function.update_of_ne (by omega), if_neg (by omega), dif_pos (by omega)]
    congr 1; omega

set_option maxHeartbeats 1000000 in
theorem main : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ ε : ℚ), F.HasShape (1 + n) n →
    0 < δ → 0 < ε →
    (ε : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ ε' : ℝ, 0 < ε' →
    ε' ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ ++ encRat ε).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (F.outVal (Function.update v 0 ε) o - v (1 + o)) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ : ℝ) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by
  obtain ⟨c0, hEC⟩ := L56.effective_circuit
  refine ⟨2 * c0 + 4004 ^ c0, fun F n δ ε hF hδ hε hεθ ε' hε' hε'θ v hv hres => ?_⟩
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨L1, hL1⟩ : ∃ L, L = (encCircuit F ++ encRat δ).length := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L, L = (encCircuit F ++ encRat δ ++ encRat ε).length := ⟨_, rfl⟩
  obtain ⟨LH, hLH⟩ : ∃ L, L = (encCircuit (H F n ε) ++ encRat δ).length := ⟨_, rfl⟩
  rw [← hL1] at hεθ
  rw [← hL2] at hε'θ
  have hδlen : 1 ≤ (encRat δ).length := by simp [encRat, encInt]
  have hL1pos : 1 ≤ L1 := by rw [hL1, List.length_append]; omega
  have hL2pos : 1 ≤ L2 := by rw [hL2, List.length_append, List.length_append]; omega
  have hLHb : LH ≤ 4004 * L2 ^ 2 := by
    have h1 := H_enc F n ε hF
    have h2 : (encCircuit F).length + (encRat ε).length + (encRat δ).length ≤ L2 := by
      rw [hL2]; simp only [List.length_append]; omega
    rw [hLH, List.length_append]
    have h3 : ((encCircuit F).length + (encRat ε).length + 1) ^ 2 ≤ (L2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hεc : (ε : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c0 + c0)) := by
    rw [← hL1]; exact hεθ.trans (theta_anti _ _ (arith1 c0 L1 hL1pos))
  have hε'c : ε' ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit (H F n ε) ++ encRat δ).length ^ c0 + c0)) := by
    rw [← hLH]; exact hε'θ.trans (theta_anti _ _ (arith2 c0 L2 LH hL2pos hLHb))
  have hε'1 : ε' ≤ 1 := hε'θ.trans (pow_le_one₀ (by norm_num) (by norm_num))
  -- residuals
  set r : ℕ → ℝ := fun o => v (1 + o) - F.outVal (Function.update v 0 (ε : ℝ)) o with hrdef
  have hr : ∀ o, o < n → |r o| ≤ ε' := by
    intro o ho
    apply abs_le_of_sq_le_sq _ hε'.le
    have h1 : (F.outVal (Function.update v 0 (ε : ℝ)) o - v (1 + o)) ^ 2 ≤ ε' ^ 2 :=
      le_trans (Finset.single_le_sum
        (f := fun o => (F.outVal (Function.update v 0 (ε : ℝ)) o - v (1 + o)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.2 ho)) hres
    calc r o ^ 2 = (F.outVal (Function.update v 0 (ε : ℝ)) o - v (1 + o)) ^ 2 := by
          simp only [hrdef]; ring
      _ ≤ _ := h1
  -- the fixed point of `H`
  set V : ℕ → ℝ := fun t => if t < 1 + n then v t else (1 + r (t - (1 + n))) / 2 with hVdef
  have hVlo : ∀ k, k < 1 + n → V k = v k := fun k hk => by simp [hVdef, hk]
  have hVhi : ∀ o, V (1 + n + o) = (1 + r o) / 2 := fun o => by
    simp only [hVdef]; rw [if_neg (by omega)]; congr 3; omega
  have hVcube : ∀ k, 1 ≤ k → k < 1 + 2 * n → V k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk1 hk2
    by_cases hk : k < 1 + n
    · rw [hVlo k hk]; exact hv k hk1 hk
    · obtain ⟨o, rfl⟩ : ∃ o, k = 1 + n + o := ⟨k - (1 + n), by omega⟩
      rw [hVhi]
      have := abs_le.1 ((hr o (by omega)).trans hε'1)
      constructor <;> linarith [this.1, this.2]
  have hVfix : ∀ o, o < 2 * n →
      (H F n ε).outVal (Function.update V 0 ε') o = V (1 + o) := by
    intro o ho
    by_cases hon : o < n
    · rw [H_outLo F n ε hF _ o hon, Function.update_idem]
      have hcg : F.outVal (Function.update V 0 (ε : ℝ)) o =
          F.outVal (Function.update v 0 (ε : ℝ)) o := by
        apply outVal_congr F hF.1
        intro k hk
        rw [hF.2.1] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hVlo k hk]
      rw [hcg, Function.update_self, Function.update_of_ne (by omega), hVhi,
        show (1 + r o) / 2 + (1 + r o) / 2 - 1 = r o by ring, clampE_id _ _ (hr o hon),
        hVlo (1 + o) (by omega)]
      simp only [hrdef]; ring
    · obtain ⟨o', rfl⟩ : ∃ o', o = n + o' := ⟨o - n, by omega⟩
      rw [H_outHi F n ε hF _ o' (by omega), Function.update_of_ne (by omega)]
      congr 1; omega
  obtain ⟨W, hW1, hW2⟩ := hEC (H F n ε) (2 * n) δ (H_wf F n ε hF) hδ ε' hε' hε'c V hVcube hVfix
  -- `W` is an exact fixed point of `F_ε` in the cube
  have hWcube : ∀ k, 1 ≤ k → k < 1 + n → W k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = 1 + i := ⟨k - 1, by omega⟩
    have hb : ∀ η : ℝ, 0 < η → -η ≤ W (1 + i) ∧ W (1 + i) ≤ 1 + η := by
      intro η hη
      obtain ⟨e'', -, -, V'', hV''c, -, hnear⟩ := hW2 η hη
      have h1 := coord_lt (2 * n) (fun k => W (1 + k)) (fun k => V'' (1 + k)) η hη hnear i (by omega)
      have h2 := hV''c (1 + i) (by omega) (by omega)
      rw [abs_lt] at h1
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
    constructor
    · by_contra hc; push Not at hc
      have := (hb (-W (1 + i) / 2) (by linarith)).1; linarith
    · by_contra hc; push Not at hc
      have := (hb ((W (1 + i) - 1) / 2) (by linarith)).2; linarith
  have hWfix : ∀ o, o < n → F.outVal (Function.update W 0 (ε : ℝ)) o = W (1 + o) := by
    intro o ho
    set w0 : Fin n → ℝ := fun i => W (1 + i) with hw0
    set G : (Fin n → ℝ) → ℝ := fun x => F.outVal (inpOf (ε : ℝ) x) o with hGdef
    have hG : Continuous G := outVal_cont F (fun x => inpOf (ε : ℝ) x) (inpOf_cont (ε : ℝ)) o
    rw [agree_inpOf F n hF (ε : ℝ) W o]
    show G w0 = W (1 + o)
    have hsmall : ∀ η0 : ℝ, 0 < η0 → |W (1 + o) - G w0| < 3 * η0 := by
      intro η0 hη0
      obtain ⟨ρ, hρ, hcont⟩ := Metric.continuous_iff.1 hG w0 η0 hη0
      set η := min ρ η0 with hηdef
      have hη : 0 < η := lt_min hρ hη0
      obtain ⟨e'', he''0, he''η, V'', -, hV''fix, hnear⟩ := hW2 η hη
      have hc : ∀ i, i < 2 * n → |W (1 + i) - V'' (1 + i)| < η := fun i hi =>
        coord_lt (2 * n) (fun k => W (1 + k)) (fun k => V'' (1 + k)) η hη hnear i hi
      set x'' : Fin n → ℝ := fun i => V'' (1 + i)
      have hdist : dist x'' w0 < ρ := by
        rw [dist_pi_lt_iff hρ]
        intro i
        rw [Real.dist_eq, abs_sub_comm]
        exact (hc i (by omega)).trans_le (min_le_left _ _)
      have hG1 : |G x'' - G w0| < η0 := by
        have := hcont x'' hdist; rwa [Real.dist_eq] at this
      have hfx := hV''fix o (by omega)
      rw [H_outLo F n ε hF _ o ho, Function.update_idem, Function.update_self,
        agree_inpOf F n hF (ε : ℝ) V'' o] at hfx
      have hcl := clampE_abs e'' ((Function.update V'' 0 e'') (1 + n + o) +
        (Function.update V'' 0 e'') (1 + n + o) - 1) he''0.le
      have hGx : |V'' (1 + o) - G x''| ≤ e'' := by
        rw [← hfx]; simp only [hGdef, x'']; rwa [add_sub_cancel_left]
      have h3 := hc o (by omega)
      have hη1 : η ≤ η0 := min_le_right _ _
      calc |W (1 + o) - G w0|
          = |(W (1 + o) - V'' (1 + o)) + (V'' (1 + o) - G x'') + (G x'' - G w0)| := by ring_nf
        _ ≤ |W (1 + o) - V'' (1 + o)| + |V'' (1 + o) - G x''| + |G x'' - G w0| := abs_add_three _ _ _
        _ < η0 + η0 + η0 := by
            have : e'' < η0 := he''η.trans_le hη1
            linarith
        _ = 3 * η0 := by ring
    by_contra hne
    have hpos : 0 < |W (1 + o) - G w0| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have := hsmall (|W (1 + o) - G w0| / 3) (by positivity)
    linarith
  obtain ⟨w, hw1, hw2⟩ := hEC F n δ hF hδ (ε : ℝ) hε0 hεc W hWcube hWfix
  refine ⟨w, ?_, hw2⟩
  have hvW : ∑ k ∈ Finset.range n, (v (1 + k) - W (1 + k)) ^ 2 ≤ ((δ : ℝ) / 2) ^ 2 := by
    refine le_trans ?_ hW1
    calc ∑ k ∈ Finset.range n, (v (1 + k) - W (1 + k)) ^ 2
        = ∑ k ∈ Finset.range n, (V (1 + k) - W (1 + k)) ^ 2 := by
          apply Finset.sum_congr rfl; intro k hk
          rw [hVlo _ (by have := Finset.mem_range.1 hk; omega)]
      _ ≤ ∑ k ∈ Finset.range (2 * n), (V (1 + k) - W (1 + k)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            (fun _ _ _ => sq_nonneg _)
  calc ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2
      ≤ ∑ k ∈ Finset.range n, (2 * (v (1 + k) - W (1 + k)) ^ 2 + 2 * (W (1 + k) - w (1 + k)) ^ 2) := by
        apply Finset.sum_le_sum; intro k _
        nlinarith [sq_nonneg (v (1 + k) - 2 * W (1 + k) + w (1 + k))]
    _ = 2 * ∑ k ∈ Finset.range n, (v (1 + k) - W (1 + k)) ^ 2 +
          2 * ∑ k ∈ Finset.range n, (W (1 + k) - w (1 + k)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ((δ : ℝ) / 2) ^ 2 + 2 * ((δ : ℝ) / 2) ^ 2 := by linarith
    _ = (δ : ℝ) ^ 2 := by ring

end ProperEqExtensive.EFA

open ProperEqExtensive in
theorem solution : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ ε : ℚ), F.HasShape (1 + n) n →
    0 < δ → 0 < ε →
    (ε : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ ε' : ℝ, 0 < ε' →
    ε' ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ ++ encRat ε).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (F.outVal (Function.update v 0 ε) o - v (1 + o)) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ : ℝ) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 :=
  ProperEqExtensive.EFA.main
