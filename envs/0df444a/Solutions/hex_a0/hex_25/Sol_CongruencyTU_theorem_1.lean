-- Prove2me | solution 1 for CongruencyTU.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:15:10.799169+00:00
-- url     : https://prove2.me/submissions/83224249-fbda-41c9-ade3-4c0636a1802f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Theorems.hex_e1.hex_31.Thm_CongruencyTU_theorem_2

open Classical
open CongruencyTU

namespace T1Red


theorem poly_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Halted states are fixed points. -/
theorem step_halted {P : Program} {O : Oracle} {c : ℕ → Bool} {s : State}
    (h : isHalted P s = true) : step P O c s = s := by
  unfold isHalted at h
  unfold step
  split <;> simp_all

theorem step_cost_le (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State) :
    s.cost ≤ (step P O c s).cost := by
  unfold step
  split <;> simp [State.setNext] <;> omega

theorem step_coins_inv (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State)
    (h : s.coinsRead ≤ s.cost) : (step P O c s).coinsRead ≤ (step P O c s).cost := by
  unfold step
  split <;> (try simp only [State.setNext]) <;> omega


theorem run_coins_le (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (t : ℕ) :
    (run P O c I t).coinsRead ≤ (run P O c I t).cost := by
  induction t with
  | zero => simp [run, initState]
  | succ t ih => exact step_coins_inv P O c _ ih

theorem run_cost_mono (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) {t t' : ℕ}
    (h : t ≤ t') : (run P O c I t).cost ≤ (run P O c I t').cost := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (step_cost_le P O c _)

theorem run_stable (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) {t0 : ℕ}
    (h : isHalted P (run P O c I t0) = true) : ∀ t, t0 ≤ t → run P O c I t = run P O c I t0 := by
  intro t ht
  induction ht with
  | refl => rfl
  | step _ ih =>
    show step P O c (run P O c I _) = _
    rw [ih]; exact step_halted h

theorem step_agree {P : Program} {O : Oracle} {c c' : ℕ → Bool} {N : ℕ}
    (hc : ∀ i < N, c i = c' i) (s : State) (hs : s.coinsRead ≤ s.cost)
    (hN : (step P O c' s).cost ≤ N) : step P O c s = step P O c' s := by
  unfold step at hN ⊢
  split
  all_goals (rename_i heq; simp only [heq] at hN; try rfl)
  simp only [State.setNext] at hN
  rw [hc s.coinsRead (by omega)]

theorem run_agree {P : Program} {O : Oracle} {c c' : ℕ → Bool} {N : ℕ} (I : List ℤ)
    (hc : ∀ i < N, c i = c' i) : ∀ t, (run P O c' I t).cost ≤ N →
      run P O c I t = run P O c' I t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have h' : (run P O c' I t).cost ≤ N := (step_cost_le P O c' _).trans h
    show step P O c (run P O c I t) = step P O c' (run P O c' I t)
    rw [ih h']
    exact step_agree hc _ (run_coins_le P O c' I t) h

theorem run_agree_all {P : Program} {O : Oracle} {c c' : ℕ → Bool} {N : ℕ} (I : List ℤ)
    (hc : ∀ i < N, c i = c' i) {t0 : ℕ} (hh : isHalted P (run P O c' I t0) = true)
    (hcost : (run P O c' I t0).cost ≤ N) : ∀ t, run P O c I t = run P O c' I t := by
  have hle : ∀ t ≤ t0, run P O c I t = run P O c' I t := fun t ht =>
    run_agree I hc t ((run_cost_mono P O c' I ht).trans hcost)
  intro t
  rcases le_or_gt t t0 with ht | ht
  · exact hle t ht
  · have h0 := hle t0 le_rfl
    have hh' : isHalted P (run P O c I t0) = true := by rw [h0]; exact hh
    rw [run_stable P O c I hh' t ht.le, run_stable P O c' I hh t ht.le, h0]

/-- Relocate an instruction by `o` (only jump targets move). -/
def shiftInstr (o : ℕ) : Instr → Instr
  | .jle a b t => .jle a b (t + o)
  | i => i

def shiftProg (o : ℕ) (P : Program) : Program := P.map (shiftInstr o)

/-- A state of the relocated program: program counter and cost are offset by `o`. -/
def shiftS (o : ℕ) (s : State) : State := { s with pc := s.pc + o, cost := s.cost + o }

theorem get_shift (pre P : Program) (s : State) :
    (pre ++ shiftProg pre.length P)[s.pc + pre.length]? = (P[s.pc]?).map (shiftInstr pre.length) := by
  rw [List.getElem?_append_right (by omega)]
  simp [shiftProg]

theorem isHalted_shift (pre P : Program) (s : State) :
    isHalted (pre ++ shiftProg pre.length P) (shiftS pre.length s) = isHalted P s := by
  unfold isHalted
  have := get_shift pre P s
  simp only [shiftS] at this ⊢
  rw [this]
  cases h : P[s.pc]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem step_shift (pre P : Program) (O : Oracle) (c : ℕ → Bool) (s : State) :
    step (pre ++ shiftProg pre.length P) O c (shiftS pre.length s) =
      shiftS pre.length (step P O c s) := by
  have hg := get_shift pre P s
  unfold step
  simp only [shiftS] at hg ⊢
  rw [hg]
  cases h : P[s.pc]? with
  | none => rfl
  | some i =>
    cases i with
    | jle a b t =>
      simp only [shiftInstr, Option.map_some, State.mk.injEq]
      by_cases hab : s.reg a ≤ s.reg b
      · simp [hab]; omega
      · simp [hab]; omega
    | coin d =>
      simp only [shiftInstr, Option.map_some, State.setNext, State.mk.injEq]
      exact ⟨by omega, rfl, trivial, by omega, trivial, trivial⟩
    | _ => simp [shiftInstr, State.setNext] <;> omega

/-- Register effect of a basic instruction. -/
def bEval : Instr → (ℕ → ℤ) → (ℕ → ℤ)
  | .const d v, r => Function.update r d v
  | .copy d a, r => Function.update r d (r a)
  | .add d a b, r => Function.update r d (r a + r b)
  | .sub d a b, r => Function.update r d (r a - r b)
  | .mul d a b, r => Function.update r d (r a * r b)
  | .div d a b, r => Function.update r d (r a / r b)
  | .mod d a b, r => Function.update r d (r a % r b)
  | .load d a, r => Function.update r d (r (r a).toNat)
  | .store a v, r => Function.update r (r a).toNat (r v)
  | _, r => r

def isB : Instr → Bool
  | .const .. | .copy .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .load .. | .store .. =>
    true
  | _ => false

theorem step_basic {Q : Program} {O : Oracle} {c : ℕ → Bool} {s : State} {i : Instr}
    (hQ : Q[s.pc]? = some i) (hi : isB i = true) :
    step Q O c s = { s with reg := bEval i s.reg, pc := s.pc + 1, cost := s.cost + 1 } := by
  unfold step
  rw [hQ]
  cases i <;> simp_all [isB, bEval, State.setNext]

def evalL (l : List Instr) (r : ℕ → ℤ) : ℕ → ℤ := l.foldl (fun r i => bEval i r) r

/-- The prefix state after `t` straight-line steps. -/
def preState (l : List Instr) (I : List ℤ) (t : ℕ) : State :=
  { pc := t, reg := evalL (l.take t) (initState I).reg, coinsRead := 0, cost := t, queries := 0,
    ansBits := 0 }

theorem run_prefix (pre rest : Program) (hb : ∀ i ∈ pre, isB i = true) (O : Oracle) (c : ℕ → Bool)
    (I : List ℤ) : ∀ t ≤ pre.length, run (pre ++ rest) O c I t = preState pre I t := by
  intro t
  induction t with
  | zero => intro _; simp [run, preState, evalL, initState]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hlt : t < pre.length := by omega
    show step (pre ++ rest) O c (run (pre ++ rest) O c I t) = _
    rw [h1]
    have hget : (pre ++ rest)[(preState pre I t).pc]? = some pre[t] := by
      simp only [preState]
      rw [List.getElem?_append_left hlt]
      exact List.getElem?_eq_getElem hlt
    rw [step_basic hget (hb _ (List.getElem_mem hlt))]
    simp only [preState, evalL, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]



def Fits (s : ℕ) (r : ℕ → ℤ) : Prop := ∀ j, (r j).natAbs < 2 ^ s

def constOK (s : ℕ) : Instr → Prop
  | .const _ v => v.natAbs < 2 ^ s
  | _ => True

theorem fits_mono {s s' : ℕ} {r : ℕ → ℤ} (h : Fits s r) (hs : s ≤ s') : Fits s' r :=
  fun j => lt_of_lt_of_le (h j) (Nat.pow_le_pow_right (by norm_num) hs)

theorem fits_update {s : ℕ} {r : ℕ → ℤ} (h : Fits s r) (d : ℕ) {v : ℤ} (hv : v.natAbs < 2 ^ s) :
    Fits s (Function.update r d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

theorem fits_bEval {s : ℕ} {r : ℕ → ℤ} (h : Fits s r) (hs : 1 ≤ s) (i : Instr)
    (hc : constOK s i) : Fits (2 * s) (bEval i r) := by
  have h2 : Fits (2 * s) r := fits_mono h (by omega)
  have hp : (2 : ℕ) ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← pow_add]; ring_nf
  have hsum : ∀ a b : ℕ, a < 2 ^ s → b < 2 ^ s → a + b < 2 ^ (2 * s) := by
    intro a b ha hb
    have : (2 : ℕ) ^ s + 2 ^ s ≤ 2 ^ (2 * s) := by
      rw [← hp]
      have : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      nlinarith
    omega
  cases i with
  | const d v =>
    exact fits_update h2 d (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | copy d a => exact fits_update h2 d (h2 a)
  | add d a b =>
    exact fits_update h2 d (lt_of_le_of_lt (Int.natAbs_add_le _ _) (hsum _ _ (h a) (h b)))
  | sub d a b =>
    exact fits_update h2 d (lt_of_le_of_lt (Int.natAbs_sub_le _ _) (hsum _ _ (h a) (h b)))
  | mul d a b =>
    refine fits_update h2 d ?_
    rw [Int.natAbs_mul, ← hp]
    exact Nat.mul_lt_mul'' (h a) (h b)
  | div d a b =>
    exact fits_update h2 d (lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) (h2 a))
  | mod d a b =>
    refine fits_update h2 d ?_
    by_cases hb : r b = 0
    · rw [hb, Int.emod_zero]; exact h2 a
    · have h0 := Int.emod_nonneg (r a) hb
      have h1 := Int.emod_lt (r a) hb
      have : (r a % r b).natAbs < (r b).natAbs := by omega
      exact lt_trans this (h2 b)
  | load d a => exact fits_update h2 d (h2 _)
  | store a v => exact fits_update h2 _ (h2 v)
  | jle a b t => exact h2
  | coin d => exact h2
  | query a => exact h2
  | halt => exact h2

theorem fits_evalL (l : List Instr) (s : ℕ) (hl : ∀ i ∈ l, ∀ s', s ≤ s' → constOK s' i)
    (hs : 1 ≤ s) : ∀ (r : ℕ → ℤ), Fits s r → Fits (2 ^ l.length * s) (evalL l r) := by
  induction l generalizing s with
  | nil => intro r h; simpa [evalL] using h
  | cons i l ih =>
    intro r h
    have h1 := fits_bEval h hs i (hl i (by simp) s le_rfl)
    have := ih (2 * s) (fun i' hi' s' hs' => hl i' (by simp [hi']) s' (by omega)) (by omega)
      (bEval i r) h1
    simpa [evalL, List.foldl_cons, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this



theorem count_restrict (N2 e : ℕ) (f : (Fin N2 → Bool) → Prop) :
    (Finset.univ.filter (fun c : Fin (N2 + e) → Bool => f (fun i => c (Fin.castAdd e i)))).card =
      (Finset.univ.filter f).card * 2 ^ e := by
  rw [← Finset.card_map (Fin.appendEquiv N2 e).symm.toEmbedding]
  have : (Finset.univ.filter (fun c : Fin (N2 + e) → Bool => f (fun i => c (Fin.castAdd e i)))).map
      (Fin.appendEquiv N2 e).symm.toEmbedding = (Finset.univ.filter f) ×ˢ Finset.univ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, Equiv.symm_symm]
    simp [Fin.appendEquiv, Fin.append_left]
  rw [this, Finset.card_product]
  simp


def pre : Program :=
  [.add 0 0 0, .store 0 1, .const 1 2, .div 0 0 1, .load 1 0, .mod 1 1 3, .const 3 1, .add 0 0 3,
   .store 0 1, .sub 0 0 3, .store 0 3, .add 0 0 0, .load 1 0, .const 3 0, .store 0 3, .const 3 2,
   .div 0 0 3, .const 3 1, .add 0 0 3, .const 3 3]


theorem pre_eval (g : ℕ → ℤ) (L : ℕ) (hL : 4 ≤ L) (h0 : g 0 = L) (h3 : g 3 = 3) :
    evalL pre g = fun j => if j = 0 then (L : ℤ) + 1 else if j = L then 1 else
      if j = L + 1 then g L % 3 else if j = 2 * L then 0 else g j := by
  have e1 : ((L : ℤ) + L).toNat = 2 * L := by omega
  have e2 : ((L : ℤ) + L) / 2 = L := by omega
  have e3 : ((L : ℤ) + 1).toNat = L + 1 := by omega
  have e4 : ((L : ℤ) + 1 - 1) = L := by omega
  have e5 : ((L : ℤ)).toNat = L := by omega
  have a1 : (2 * L ≠ 0) := by omega
  have a2 : (2 * L ≠ 1) := by omega
  have a3 : (2 * L ≠ 3) := by omega
  have a4 : (L ≠ 0) := by omega
  have a5 : (L ≠ 1) := by omega
  have a6 : (L ≠ 3) := by omega
  have a7 : (L + 1 ≠ 0) := by omega
  have a8 : (L + 1 ≠ 1) := by omega
  have a9 : (L + 1 ≠ 3) := by omega
  have b1 : (L + 1 ≠ 2 * L) := by omega
  have b2 : (L ≠ 2 * L) := by omega
  have b3 : (2 * L ≠ L) := by omega
  have b4 : (2 * L ≠ L + 1) := by omega
  have b5 : (L ≠ L + 1) := by omega
  funext j
  simp [evalL, pre, bEval, Function.update_apply, h0, h3, e1, e2, e3, e4, e5, a1, a2, a3, a4, a5,
    a6, a7, a8, a9, b1, b2, b3, b4, b5, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5,
    Ne.symm a6, Ne.symm a7, Ne.symm a8, Ne.symm a9]
  split_ifs <;> first | rfl | omega | (subst_vars; simp_all) | skip


/-! ## The instance translation `CCTUF → R-CCTUF` with `R = {r mod m}` -/

/-- The R-CCTUF instance with the single target residue `r mod m`. -/
def toR (a : CInst) : RInst :=
  { k := a.k, n := a.n, T := a.T, b := a.b, m := a.m, γ := a.γ, R := {(a.r % (a.m : ℤ)).toNat} }

/-- The common head `[k, n, m] ++ T ++ b ++ γ` of both encodings. -/
def encA (a : CInst) : List ℤ :=
  [(a.k : ℤ), (a.n : ℤ), (a.m : ℤ)] ++ encMat a.T ++ encVec a.b ++ encVec a.γ

theorem encC_eq (a : CInst) : a.enc = encA a ++ [a.r] := rfl

theorem toNat_emod (a : CInst) (hm : 0 < a.m) :
    (((a.r % (a.m : ℤ)).toNat : ℕ) : ℤ) = a.r % (a.m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem encR_eq (a : CInst) (hm : 0 < a.m) : (toR a).enc = encA a ++ [1, a.r % (a.m : ℤ)] := by
  simp only [RInst.enc, toR, encA, encRes, Finset.card_singleton, Finset.sort_singleton,
    List.map_cons, List.map_nil, toNat_emod a hm]
  simp

theorem encA_len (a : CInst) : 3 ≤ (encA a).length := by
  simp [encA]

theorem bitSize_append (l l' : List ℤ) : bitSize (l ++ l') = bitSize l + bitSize l' := by
  simp [bitSize, List.map_append, List.sum_append]

theorem length_le_bitSize (l : List ℤ) : l.length ≤ bitSize l := by
  induction l with
  | nil => simp [bitSize]
  | cons z l ih =>
    simp only [bitSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem size_le_bitSize {l : List ℤ} {z : ℤ} (hz : z ∈ l) : Nat.size z.natAbs ≤ bitSize l := by
  have : 1 + Nat.size z.natAbs ≤ bitSize l :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨z, hz, rfl⟩)
  omega

theorem fits_init (I : List ℤ) : Fits (bitSize I + 2) (initState I).reg := by
  intro j
  have h4 : bitSize I < 2 ^ (bitSize I + 2) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [initState]
  split_ifs with hj
  · simp only [Int.natAbs_natCast]
    exact lt_of_le_of_lt (length_le_bitSize I) h4
  · rcases lt_or_ge (j - 1) I.length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl]
      have hz := size_le_bitSize (List.getElem_mem hl)
      exact lt_of_lt_of_le (Nat.lt_size_self _)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [List.getD_eq_default _ _ hl]
      simp

theorem pre_constOK : ∀ i ∈ pre, ∀ s', 2 ≤ s' → constOK s' i := by
  intro i hi s' hs'
  have h4 : (4 : ℕ) ≤ 2 ^ s' :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s' := Nat.pow_le_pow_right (by norm_num) hs'
  simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp [constOK] <;> omega

theorem pre_isB : ∀ i ∈ pre, isB i = true := by
  intro i hi
  simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> rfl

theorem pre_length : pre.length = 20 := rfl

/-- After the prefix, the registers hold exactly the initial registers of the R-CCTUF encoding. -/
theorem pre_correct (a : CInst) (hm : a.m = 3) :
    evalL pre (initState a.enc).reg = (initState (toR a).enc).reg := by
  have hm0 : 0 < a.m := by omega
  set L := a.enc.length with hLdef
  have hLA : L = (encA a).length + 1 := by simp [hLdef, encC_eq]
  have h3A := encA_len a
  have hL : 4 ≤ L := by omega
  have g0 : (initState a.enc).reg 0 = L := by simp [initState, hLdef]
  have g3 : (initState a.enc).reg 3 = 3 := by
    simp [initState, encC_eq, encA, hm]
  have gL : (initState a.enc).reg L = a.r := by
    simp only [initState]
    rw [if_neg (by omega), encC_eq, List.getD_append_right _ _ _ _ (by omega)]
    simp [show L - 1 - (encA a).length = 0 by omega]
  rw [pre_eval _ L hL g0 g3, gL, encR_eq a hm0]
  funext j
  simp only [initState, List.length_append, List.length_cons, List.length_nil, hm]
  by_cases j0 : j = 0
  · simp [j0, hLA]; ring
  simp only [j0, if_false]
  by_cases jL : j = L
  · rw [if_pos jL, List.getD_append_right _ _ _ _ (by omega)]
    simp [show j - 1 - (encA a).length = 0 by omega]
  rw [if_neg jL]
  by_cases jL1 : j = L + 1
  · rw [if_pos jL1, List.getD_append_right _ _ _ _ (by omega)]
    simp [show j - 1 - (encA a).length = 1 by omega]
  rw [if_neg jL1]
  by_cases j2 : j = 2 * L
  · rw [if_pos j2, List.getD_eq_default _ _ (by simp; omega)]
  rw [if_neg j2, encC_eq]
  rcases lt_or_ge (j - 1) (encA a).length with hl | hl
  · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ hl]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem bitSize_toR (a : CInst) (hm : a.m = 3) : bitSize (toR a).enc ≤ bitSize a.enc + 4 := by
  rw [encR_eq a (by omega), encC_eq, bitSize_append, bitSize_append]
  have hx : Nat.size (a.r % (a.m : ℤ)).natAbs ≤ 2 := by
    rw [Nat.size_le]
    have h1 := Int.emod_nonneg a.r (show (a.m : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos a.r (show (0 : ℤ) < a.m by omega)
    rw [hm] at h1 h2 ⊢
    omega
  simp only [bitSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx ⊢
  simp
  omega

theorem len_toR (a : CInst) (hm : 0 < a.m) : (toR a).enc.length = a.enc.length + 1 := by
  rw [encR_eq a hm, encC_eq]; simp

theorem isSol_iff (a : CInst) (hm : 0 < a.m) (x : Fin a.n → ℤ) :
    (toR a).IsSol x ↔ a.IsSol x := by
  simp only [RInst.IsSol, RInst.Relaxed, CInst.IsSol, toR, Finset.mem_singleton, exists_eq_left]
  have e := toNat_emod a hm
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (Int.mod_modEq _ _)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (Int.mod_modEq _ _).symm⟩

theorem valid_toR (a : CInst) (hV : a.Valid) : (toR a).Valid := by
  refine ⟨hV.1, hV.2, ?_⟩
  intro r hr
  simp only [toR, Finset.mem_singleton] at hr
  subst hr
  have h1 := Int.emod_nonneg a.r (show (a.m : ℤ) ≠ 0 by have := hV.2; omega)
  have h2 := Int.emod_lt_of_pos a.r (show (0 : ℤ) < a.m by have := hV.2; omega)
  show (a.r % (a.m : ℤ)).toNat < a.m
  omega

end T1Red

namespace T1Red

theorem sim (a : CInst) (hm : a.m = 3) (P : Program) (cc : ℕ → Bool) :
    ∀ t, run (pre ++ shiftProg pre.length P) noOracle cc a.enc (t + pre.length) =
      shiftS pre.length (run P noOracle cc (toR a).enc t) := by
  intro t
  induction t with
  | zero =>
    rw [Nat.zero_add, run_prefix pre _ pre_isB noOracle cc a.enc pre.length le_rfl]
    simp only [preState, List.take_length]
    rw [pre_correct a hm]
    simp [shiftS, run, initState]
  | succ t ih =>
    rw [show t + 1 + pre.length = (t + pre.length) + 1 by omega]
    show step _ _ _ (run _ _ _ _ (t + pre.length)) = shiftS _ (step _ _ _ (run _ _ _ _ t))
    rw [ih, step_shift]

theorem prefix_bits (a : CInst) (P : Program) (cc : ℕ → Bool) (t : ℕ) (ht : t ≤ pre.length)
    (j : ℕ) : Nat.size ((run (pre ++ shiftProg pre.length P) noOracle cc a.enc t).reg j).natAbs ≤
      2 ^ 20 * (bitSize a.enc + 2) ∧
      (run (pre ++ shiftProg pre.length P) noOracle cc a.enc t).ansBits = 0 := by
  rw [run_prefix pre _ pre_isB noOracle cc a.enc t ht]
  refine ⟨?_, rfl⟩
  simp only [preState]
  have hf := fits_evalL (pre.take t) (bitSize a.enc + 2)
    (fun i hi s' hs' => pre_constOK i (List.mem_of_mem_take hi) s' (by omega)) (by omega)
    _ (fits_init a.enc)
  have hlen : (pre.take t).length ≤ 20 := by simp [pre_length]
  rw [Nat.size_le]
  exact lt_of_lt_of_le (hf j) (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlen)))

end T1Red

open T1Red in
theorem solution :
    RandSolves CInst.enc (fun P => P.enc.length) (fun P => P.Valid ∧ P.m = 3) (fun P => P.n)
      CInst.Feasible CInst.SolOut := by
  obtain ⟨P, p, q, hP⟩ := CongruencyTU.theorem_2 3 Nat.prime_three
  refine ⟨pre ++ shiftProg pre.length P, p.comp (Polynomial.X + 1) + 20,
    q.comp (Polynomial.X + 5) + Polynomial.C (2 ^ 20) * (Polynomial.X + 2), ?_⟩
  rintro a ⟨hV, hm⟩
  have hm0 : 0 < a.m := hV.2
  have hR := hP (toR a) ⟨valid_toR a hV, hm, by simp [toR]⟩
  simp only at hR ⊢
  obtain ⟨hRB, hInf, hFeas⟩ := hR
  set Q := pre ++ shiftProg pre.length P with hQ
  set I := a.enc with hI
  set J := (toR a).enc with hJ
  set N2 := p.eval J.length with hN2
  have hJlen : J.length = I.length + 1 := len_toR a hm0
  have hN1 : (p.comp (Polynomial.X + 1) + 20).eval I.length = N2 + pre.length := by
    simp [hN2, hJlen, Polynomial.eval_comp, pre_length]
  have hq1 : ∀ y, (q.comp (Polynomial.X + 5) + Polynomial.C (2 ^ 20) * (Polynomial.X + 2)).eval y
      = q.eval (y + 5) + 2 ^ 20 * (y + 2) := by
    intro y; simp [Polynomial.eval_comp]
  generalize (p.comp (Polynomial.X + 1) + 20).eval I.length = N1 at hN1 ⊢
  subst hN1
  -- the key facts for one coin string
  have key : ∀ c : Fin (N2 + pre.length) → Bool,
      let c' : Fin N2 → Bool := fun i => c (Fin.castAdd pre.length i)
      RunBounded Q noOracle (extendCoins c) I (N2 + pre.length)
          (q.comp (Polynomial.X + 5) + Polynomial.C (2 ^ 20) * (Polynomial.X + 2)) I.length ∧
        outputAfter Q noOracle (extendCoins c) I (N2 + pre.length) =
          outputAfter P noOracle (extendCoins c') J N2 := by
    intro c c'
    have hagree : ∀ i < N2, extendCoins c i = extendCoins c' i := by
      intro i hi
      simp only [extendCoins, c', dif_pos hi, dif_pos (show i < N2 + pre.length by omega)]
      rfl
    obtain ⟨⟨u, hu, hcu⟩, hbits⟩ := hRB c'
    have hrun := run_agree_all J hagree hu hcu
    have hsim : ∀ t, run Q noOracle (extendCoins c) I (t + pre.length) =
        shiftS pre.length (run P noOracle (extendCoins c') J t) := by
      intro t; rw [sim a hm P (extendCoins c) t, hrun t]
    refine ⟨⟨⟨u + pre.length, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hsim, isHalted_shift]; exact hu
    · rw [hsim (u)]
      show (run P noOracle (extendCoins c') J u).cost + pre.length ≤ N2 + pre.length
      omega
    · intro t j
      rw [hq1]
      rcases le_or_gt t pre.length with ht | ht
      · obtain ⟨h1, h2⟩ := prefix_bits a P (extendCoins c) t ht j
        rw [h2]
        refine h1.trans (le_trans ?_ (Nat.le_add_left _ _))
        have : bitSize a.enc + 2 ≤ bitSize I + I.length + 0 + 2 := by rw [← hI]; omega
        exact Nat.mul_le_mul_left _ this
      · obtain ⟨u', rfl⟩ : ∃ u', t = u' + pre.length := ⟨t - pre.length, by omega⟩
        rw [hsim]
        simp only [shiftS]
        refine (hbits u' j).trans ?_
        have hb : bitSize J ≤ bitSize I + 4 := bitSize_toR a hm
        have : bitSize J + J.length + (run P noOracle (extendCoins c') J u').ansBits ≤
            bitSize I + I.length + (run P noOracle (extendCoins c') J u').ansBits + 5 := by
          rw [hJlen]; omega
        exact (poly_mono q this).trans (Nat.le_add_right _ _)
    · simp only [outputAfter]
      rw [hsim]
      rfl
  refine ⟨fun c => (key c).1, ?_, ?_⟩
  · intro hnf c
    rw [(key c).2]
    refine hInf ?_ _
    rintro ⟨x, hx⟩
    exact hnf ⟨x, (isSol_iff a hm0 x).1 hx⟩
  · intro hf
    have hfR : (toR a).Feasible := by
      obtain ⟨x, hx⟩ := hf
      exact ⟨x, (isSol_iff a hm0 x).2 hx⟩
    have h2 := hFeas hfR
    refine le_trans h2 ?_
    have hsub : (Finset.univ.filter (fun c : Fin (N2 + pre.length) → Bool =>
        (toR a).SolOut (outputAfter P noOracle
          (extendCoins (fun i : Fin N2 => c (Fin.castAdd pre.length i))) J N2))) ⊆
        Finset.univ.filter (fun c : Fin (N2 + pre.length) → Bool =>
          a.SolOut (outputAfter Q noOracle (extendCoins c) I (N2 + pre.length))) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [(key c).2]
      obtain ⟨x, hx, hout⟩ := hc
      exact ⟨x, (isSol_iff a hm0 x).1 hx, hout⟩
    have hcard := count_restrict N2 pre.length
      (fun c' => (toR a).SolOut (outputAfter P noOracle (extendCoins c') J N2))
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    have hpos : (0 : ℚ) < 2 ^ N2 := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hle' : ((Finset.univ.filter (fun c' : Fin N2 → Bool =>
        (toR a).SolOut (outputAfter P noOracle (extendCoins c') J N2))).card : ℚ) * 2 ^ pre.length ≤
        (Finset.univ.filter (fun c : Fin (N2 + pre.length) → Bool =>
          a.SolOut (outputAfter Q noOracle (extendCoins c) I (N2 + pre.length)))).card := by
      exact_mod_cast hle
    rw [pow_add]
    nlinarith
