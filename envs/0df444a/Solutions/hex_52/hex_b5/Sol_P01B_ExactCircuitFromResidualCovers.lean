-- Prove2me | solution 1 for P01B_ExactCircuitFromResidualCovers
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T16:27:07.982636+00:00
-- url     : https://prove2.me/submissions/f60f0561-e7c9-4811-97d9-9f5c4fcc6973

import Definitions.hex_af.hex_fe.Def_P01B_StandardCircuitDAG
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace P01B

/-- The number of rounds in the residual-cover argument is enough to force
the geometric upper bound below one. This is the quantitative part of the
logarithmic iteration, with natural logarithms. -/
theorem geometric_tail_lt_one (M : Nat) (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    (M : ℝ) * (1 - p) ^ Nat.ceil ((Real.log ((M : ℝ) + 1) + 1) / p) < 1 := by
  let k : Nat := Nat.ceil ((Real.log ((M : ℝ) + 1) + 1) / p)
  have harg : (Real.log ((M : ℝ) + 1) + 1) / p ≤ (k : ℝ) := by
    simpa [k] using
      (Nat.le_ceil ((Real.log ((M : ℝ) + 1) + 1) / p))
  have hpk : Real.log ((M : ℝ) + 1) + 1 ≤ p * (k : ℝ) := by
    have h' := (div_le_iff₀ hp).mp harg
    nlinarith
  have hbase : 1 - p ≤ Real.exp (-p) := by
    have h := Real.add_one_le_exp (-p)
    linarith
  have hpow : (1 - p) ^ k ≤ Real.exp (-p) ^ k := by
    apply pow_le_pow_left₀
    · linarith
    · exact hbase
  have hpowExp : Real.exp (-p) ^ k = Real.exp (-p * (k : ℝ)) := by
    calc
      Real.exp (-p) ^ k = Real.exp ((k : ℝ) * (-p)) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp (-p * (k : ℝ)) := by congr 1 <;> ring
  have hpos : 0 < (M : ℝ) + 1 := by positivity
  have hM : (M : ℝ) ≤ Real.exp (Real.log ((M : ℝ) + 1)) := by
    rw [Real.exp_log hpos]
    linarith
  have hsum : Real.log ((M : ℝ) + 1) + (-p * (k : ℝ)) ≤ -1 := by
    linarith
  calc
    (M : ℝ) * (1 - p) ^ k
        ≤ Real.exp (Real.log ((M : ℝ) + 1)) * Real.exp (-p) ^ k :=
          mul_le_mul hM hpow (by positivity) (by positivity)
    _ = Real.exp (Real.log ((M : ℝ) + 1) - p * (k : ℝ)) := by
          rw [hpowExp, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hsum]
    _ < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by norm_num)

theorem residual_card_le {α : Type} [DecidableEq α]
    (T : Finset α) (P : α → Prop) [DecidablePred P]
    [∀ x, Decidable (¬ P x)] (p : ℝ)
    (hcover : p * (T.card : ℝ) ≤ (T.filter P).card) :
    ((T.filter fun x => ¬ P x).card : ℝ) ≤ (1 - p) * T.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) P
  have hsplitReal :
      ((T.filter P).card : ℝ) + ((T.filter fun x => ¬ P x).card : ℝ) =
        (T.card : ℝ) := by
    exact_mod_cast hsplit
  nlinarith

theorem cover_sequence_exhausts {α : Type} [DecidableEq α]
    (L : Finset α) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (accepts : Nat → α → Bool) (R : Nat → Finset α)
    (hinit : R 0 = L)
    (hrec : ∀ j, R (j + 1) =
      (R j).filter fun x => accepts j x = false)
    (hcover : ∀ j, p * (R j).card ≤
      ((R j).filter fun x => accepts j x = true).card) :
    R (Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p)) = ∅ := by
  classical
  let k := Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p)
  have hbound : ∀ j, (R j).card ≤ (L.card : ℝ) * (1 - p) ^ j := by
    intro j
    induction j with
    | zero =>
        rw [hinit]
        simp
    | succ j ih =>
        have hstep : ((R (j + 1)).card : ℝ) ≤ (1 - p) * (R j).card := by
          rw [hrec j]
          simpa using residual_card_le (R j) (fun x => accepts j x = true) p
            (hcover j)
        calc
          ((R (j + 1)).card : ℝ) ≤ (1 - p) * (R j).card := hstep
          _ ≤ (1 - p) * ((L.card : ℝ) * (1 - p) ^ j) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (L.card : ℝ) * (1 - p) ^ (j + 1) := by
            rw [pow_succ]
            ring
  have htail := geometric_tail_lt_one L.card p hp hp1
  have hcard : ((R k).card : ℝ) < 1 := by
    dsimp [k]
    exact lt_of_le_of_lt (hbound _) htail
  have hnat : (R k).card < 1 := by exact_mod_cast hcard
  have hzero : (R k).card = 0 := by omega
  have hempty : R k = ∅ := Finset.card_eq_zero.mp hzero
  simpa [k] using hempty

theorem selected_predicates_decide_exactly {α : Type} [DecidableEq α]
    (L : Finset α) (k : Nat) (accepts : Nat → α → Bool)
    (R : Nat → Finset α) (hinit : R 0 = L)
    (hrec : ∀ j, R (j + 1) =
      (R j).filter fun x => accepts j x = false)
    (hfinal : R k = ∅)
    (hsafe : ∀ j x, x ∉ L → accepts j x = false) :
    ∀ x, x ∈ L ↔ ∃ j < k, accepts j x = true := by
  classical
  intro x
  constructor
  · intro hx
    by_contra hnone
    have hmem : ∀ i, i ≤ k → x ∈ R i := by
      intro i
      induction i with
      | zero =>
          intro _
          simpa [hinit] using hx
      | succ i ih =>
          intro hi
          have hi' : i < k := by omega
          have hprev : x ∈ R i := ih (by omega)
          have hfalse : accepts i x = false := by
            cases hval : accepts i x with
            | false => rfl
            | true => exact False.elim (hnone ⟨i, hi', hval⟩)
          rw [hrec i]
          simp [hprev, hfalse]
    have hxfinal : x ∈ R k := hmem k le_rfl
    rw [hfinal] at hxfinal
    simp at hxfinal
  · rintro ⟨j, hj, hjx⟩
    by_contra hxL
    have hfalse := hsafe j x hxL
    simp [hjx] at hfalse

end P01B

namespace StandardDAG

theorem wire_append_irrel {n : Nat} (input : Fin n → Bool) (pre values : List Bool)
    (w : Nat) (h : w < n + pre.length) :
    wire n input (pre ++ values) w = wire n input pre w := by
  by_cases hw : w < n
  · simp [wire, hw]
  · have hidx : w - n < pre.length := by omega
    simp only [wire, dif_neg hw]
    rw [List.getD_append _ _ _ _ hidx]

theorem wire_shift_append {n offset : Nat} (input : Fin n → Bool)
    (pre values : List Bool) (hoff : pre.length = offset) (w : Nat) :
    wire n input (pre ++ values) (shiftWire n offset w) =
      wire n input values w := by
  by_cases hw : w < n
  · simp [wire, shiftWire, hw]
  · have hnot : ¬ w + offset < n := by omega
    have hidx : pre.length ≤ (w + offset) - n := by omega
    change wire n input (pre ++ values) (if w < n then w else w + offset) =
      wire n input values w
    rw [if_neg hw]
    simp only [wire, dif_neg hnot, dif_neg hw]
    have hidxEq : (w + offset - n) - pre.length = w - n := by
      rw [← hoff]
      omega
    rw [List.getD_append_right _ _ _ _ hidx]
    rw [hidxEq]


theorem Gate.eval_shift {n offset : Nat} (input : Fin n → Bool)
    (pre values : List Bool) (hoff : pre.length = offset) (g : Gate) :
    (shiftGate n offset g).eval n input (pre ++ values) =
      g.eval n input values := by
  cases g <;> simp [Gate.eval, shiftGate, wire_shift_append, hoff]

theorem shiftWire_lt {n off i w : Nat} (h : w < n + i) :
    shiftWire n off w < n + (i + off) := by
  unfold shiftWire
  split
  · omega
  · omega

theorem Gate.validAt_shiftWire {n off i : Nat} {g : Gate}
    (h : g.validAt n i) :
    (shiftGate n off g).validAt n (i + off) := by
  cases g with
  | const b => simp [Gate.validAt, shiftGate]
  | neg a =>
      simp [Gate.validAt, shiftGate] at h ⊢
      exact shiftWire_lt h
  | conj a b =>
      rcases h with ⟨ha, hb⟩
      simp [Gate.validAt, shiftGate]
      exact ⟨shiftWire_lt ha, shiftWire_lt hb⟩
  | disj a b =>
      rcases h with ⟨ha, hb⟩
      simp [Gate.validAt, shiftGate]
      exact ⟨shiftWire_lt ha, shiftWire_lt hb⟩

theorem GateListValid_append {n start : Nat} (xs ys : List Gate) :
    GateListValid n start (xs ++ ys) ↔
      GateListValid n start xs ∧ GateListValid n (start + xs.length) ys := by
  induction xs generalizing start with
  | nil => simp [GateListValid]
  | cons g xs ih =>
      simp only [GateListValid, List.cons_append]
      rw [ih]
      constructor
      · rintro ⟨hg, hxs, hys⟩
        have hys' : GateListValid n (start + (g :: xs).length) ys := by
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hys
        exact ⟨⟨hg, hxs⟩, hys'⟩
      · rintro ⟨⟨hg, hxs⟩, hys⟩
        have hys' : GateListValid n (start + 1 + xs.length) ys := by
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hys
        exact ⟨hg, hxs, hys'⟩

theorem GateListValid_shift {n off start : Nat} (gs : List Gate)
    (h : GateListValid n start gs) :
    GateListValid n (start + off) (gs.map (shiftGate n off)) := by
  induction gs generalizing start with
  | nil => simp [GateListValid]
  | cons g gs ih =>
      simp only [GateListValid, List.map_cons] at h ⊢
      rcases h with ⟨hg, hgs⟩
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc] using
          (Gate.validAt_shiftWire (n := n) (off := off) (i := start) hg)
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih hgs
theorem run_shift {n offset : Nat} (input : Fin n → Bool)
    (pre : List Bool) (hoff : pre.length = offset) (gs : List Gate) :
    ∀ values, GateListValid n values.length gs →
      run n input (pre ++ values) (gs.map (shiftGate n offset)) =
        pre ++ run n input values gs := by
  induction gs with
  | nil =>
      intro values _
      simp [run]
  | cons g gs ih =>
      intro values hvalid
      simp only [GateListValid] at hvalid
      rcases hvalid with ⟨hg, hgs⟩
      have htail := ih (values ++ [g.eval n input values]) (by
        simpa using hgs)
      simp only [List.map_cons, run]
      rw [Gate.eval_shift input pre values hoff g]
      simpa [List.append_assoc] using htail

theorem run_append {n : Nat} (input : Fin n → Bool) (values : List Bool)
    (xs ys : List Gate) :
    run n input values (xs ++ ys) =
      run n input (run n input values xs) ys := by
  induction xs generalizing values with
  | nil => rfl
  | cons g xs ih =>
      simp only [List.cons_append, run]
      exact ih _

theorem run_length {n : Nat} (input : Fin n → Bool)
    (values : List Bool) (gs : List Gate) :
    (run n input values gs).length = values.length + gs.length := by
  induction gs generalizing values with
  | nil => simp [run]
  | cons g gs ih =>
      simp [run, List.length_append, ih]
      omega

theorem Gate.eval_append_irrel {n : Nat} (input : Fin n → Bool)
    (values extra : List Bool) (g : Gate)
    (h : g.validAt n values.length) :
    g.eval n input (values ++ extra) = g.eval n input values := by
  cases g with
  | const b => rfl
  | neg a =>
      simp only [Gate.validAt] at h
      simp [Gate.eval, wire_append_irrel input values extra a h]
  | conj a b =>
      rcases h with ⟨ha, hb⟩
      simp [Gate.eval, wire_append_irrel input values extra a ha,
        wire_append_irrel input values extra b hb]
  | disj a b =>
      rcases h with ⟨ha, hb⟩
      simp [Gate.eval, wire_append_irrel input values extra a ha,
        wire_append_irrel input values extra b hb]

theorem wire_last {n : Nat} (input : Fin n → Bool) (values : List Bool)
    (b : Bool) :
    wire n input (values ++ [b]) (n + values.length) = b := by
  have hnot : ¬ n + values.length < n := by omega
  simp [wire, hnot, List.getD_append_right]

theorem size_orMerge {n : Nat} (a b : Circuit n) :
    (orMerge a b).size = a.size + b.size + 1 := by
  simp [Circuit.size, orMerge, List.length_append]
  omega

theorem valid_orMerge {n : Nat} (a b : Circuit n)
    (ha : a.Valid) (hb : b.Valid) : (orMerge a b).Valid := by
  let offset := a.gates.length
  let shifted := b.gates.map (shiftGate n offset)
  let root := Gate.disj a.output (shiftWire n offset b.output)
  have hroot : root.validAt n (offset + b.gates.length) := by
    simp [root, Gate.validAt]
    constructor
    · exact lt_of_lt_of_le ha.2 (by omega)
    · have h := shiftWire_lt (n := n) (off := offset) hb.2
      simpa [offset, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hshift := GateListValid_shift (n := n) (off := offset)
    (start := 0) b.gates hb.1
  have htail : GateListValid n offset (shifted ++ [root]) := by
    rw [GateListValid_append]
    constructor
    · simpa [shifted, offset] using hshift
    · simpa [GateListValid, shifted, offset, List.length_map] using hroot
  have hall : GateListValid n 0 (a.gates ++ (shifted ++ [root])) := by
    rw [GateListValid_append]
    exact ⟨ha.1, by simpa [offset] using htail⟩
  constructor
  · simpa [Circuit.Valid, orMerge, shifted, root, List.append_assoc] using hall
  · simp [Circuit.Valid, orMerge, shifted, List.length_append, List.length_map]
    omega

theorem eval_orMerge {n : Nat} (a b : Circuit n)
    (ha : a.Valid) (hb : b.Valid) (input : Fin n → Bool) :
    (orMerge a b).eval input = (a.eval input || b.eval input) := by
  let offset := a.gates.length
  let shifted := b.gates.map (shiftGate n offset)
  let root := Gate.disj a.output (shiftWire n offset b.output)
  let va := run n input [] a.gates
  let vb := run n input [] b.gates
  have hva : va.length = offset := by
    simp [va, offset, run_length]
  have hvb : vb.length = b.gates.length := by
    simp [vb, run_length]
  have haWire : wire n input (va ++ vb) a.output = wire n input va a.output :=
    wire_append_irrel input va vb a.output (by simpa [hva] using ha.2)
  have hbWire : wire n input (va ++ vb) (shiftWire n offset b.output) =
      wire n input vb b.output :=
    wire_shift_append input va vb hva b.output
  have hroot : root.eval n input (va ++ vb) =
      (a.eval input || b.eval input) := by
    change (wire n input (va ++ vb) a.output ||
      wire n input (va ++ vb) (shiftWire n offset b.output)) =
      (wire n input va a.output || wire n input vb b.output)
    rw [haWire, hbWire]
  have hshift : run n input va shifted = va ++ vb := by
    have h := run_shift input va hva b.gates [] hb.1
    simpa [shifted, vb] using h
  have hrun :
      run n input [] (a.gates ++ (shifted ++ [root])) =
        va ++ vb ++ [root.eval n input (va ++ vb)] := by
    calc
      run n input [] (a.gates ++ (shifted ++ [root])) =
          run n input va (shifted ++ [root]) := by
            simpa [va] using run_append input [] a.gates (shifted ++ [root])
      _ = run n input (run n input va shifted) [root] := run_append input va shifted [root]
      _ = run n input (va ++ vb) [root] := by rw [hshift]
      _ = va ++ vb ++ [root.eval n input (va ++ vb)] := by simp [run]
  have hresult :
      run n input [] (a.gates ++ (shifted ++ [root])) =
        va ++ vb ++ [a.eval input || b.eval input] := by
    simpa [hroot] using hrun
  have hlen : (va ++ vb).length = a.gates.length + b.gates.length := by
    simp [va, vb, run_length]
  change wire n input
      (run n input [] ((a.gates ++ shifted) ++ [root]))
      (n + a.gates.length + b.gates.length) =
      (a.eval input || b.eval input)
  rw [List.append_assoc]
  rw [hresult]
  calc
    wire n input (va ++ vb ++ [a.eval input || b.eval input])
        (n + a.gates.length + b.gates.length) =
        wire n input (va ++ vb ++ [a.eval input || b.eval input])
          (n + (va ++ vb).length) := by
            congr 1
            simp only [Nat.add_assoc]
            rw [← hlen]
    _ = (a.eval input || b.eval input) := wire_last input (va ++ vb) _



theorem falseCircuit_valid {n : Nat} : (falseCircuit : Circuit n).Valid := by
  constructor
  · change Gate.validAt n 0 (.const false) ∧ GateListValid n 1 []
    simp [Gate.validAt, GateListValid]
  · change n < n + 1
    omega

theorem falseCircuit_eval {n : Nat} (x : Fin n → Bool) :
    (falseCircuit : Circuit n).eval x = false := by
  simp [Circuit.eval, falseCircuit, run, Gate.eval, wire]


theorem join_valid {n : Nat} (cs : List (Circuit n))
    (hvalid : ∀ c ∈ cs, c.Valid) : (join cs).Valid := by
  induction cs with
  | nil => exact falseCircuit_valid
  | cons c cs ih =>
      cases cs with
      | nil => simpa [join] using hvalid c (by simp)
      | cons d ds =>
          apply valid_orMerge
          · exact hvalid c (by simp)
          · apply ih
            intro q hq
            exact hvalid q (by simp [hq])

theorem join_eval {n : Nat} (cs : List (Circuit n))
    (hvalid : ∀ c ∈ cs, c.Valid) (x : Fin n → Bool) :
    (join cs).eval x = cs.any (fun c => c.eval x) := by
  induction cs with
  | nil => simp [join, falseCircuit_eval]
  | cons c cs ih =>
      cases cs with
      | nil => simp [join]
      | cons d ds =>
          have hc : c.Valid := hvalid c (by simp)
          have htail : ∀ q ∈ d :: ds, q.Valid := by
            intro q hq
            exact hvalid q (by simp [hq])
          change (orMerge c (join (d :: ds))).eval x =
            (c :: d :: ds).any (fun q => q.eval x)
          rw [eval_orMerge c (join (d :: ds)) hc (join_valid (d :: ds) htail) x]
          simp [ih htail]

theorem join_size_le {n : Nat} (cs : List (Circuit n)) :
    (join cs).size ≤ (cs.map Circuit.size).sum + cs.length + 1 := by
  induction cs with
  | nil => simp [join, Circuit.size, falseCircuit]
  | cons c cs ih =>
      cases cs with
      | nil =>
          simp [join, Circuit.size]
          omega
      | cons d ds =>
          have htail := ih
          simp only [join]
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [size_orMerge]
          simp only [List.map_cons, List.sum_cons, List.length_cons] at htail
          omega

theorem chooseCover_spec {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c)
    (T : Finset (Fin n → Bool)) (hsub : T ⊆ L) (hn : T.Nonempty) :
    CoverSpec L S p T (chooseCover L S p hcover T hsub) := by
  classical
  simp [chooseCover, hn]
  exact Classical.choose_spec (hcover T hsub hn)

theorem chooseCover_valid {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c)
    (T : Finset (Fin n → Bool)) (hsub : T ⊆ L) :
    (chooseCover L S p hcover T hsub).Valid := by
  classical
  by_cases hn : T.Nonempty
  · exact (chooseCover_spec L S p hcover T hsub hn).1
  · simpa [chooseCover, hn] using (falseCircuit_valid : (falseCircuit : Circuit n).Valid)

theorem chooseCover_size_le {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c)
    (T : Finset (Fin n → Bool)) (hsub : T ⊆ L) :
    (chooseCover L S p hcover T hsub).size ≤ S + 1 := by
  classical
  by_cases hn : T.Nonempty
  · exact le_trans (chooseCover_spec L S p hcover T hsub hn).2.1 (Nat.le_succ S)
  · simpa [chooseCover, hn, Circuit.size, falseCircuit] using
      (show 1 ≤ S + 1 by omega)

theorem chooseCover_safe {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c)
    (T : Finset (Fin n → Bool)) (hsub : T ⊆ L)
    (x : Fin n → Bool) (hx : x ∉ L) :
    (chooseCover L S p hcover T hsub).eval x = false := by
  classical
  by_cases hn : T.Nonempty
  · exact (chooseCover_spec L S p hcover T hsub hn).2.2.1 x hx
  · simpa [chooseCover, hn] using falseCircuit_eval x

theorem residual_step {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) (j : Nat) :
    (residual L S p hcover (j + 1)).val =
      ((residual L S p hcover j).val).filter
        (fun x => (selectedAt L S p hcover j).eval x = false) := by
  rfl

theorem selected_sequence_decides {n : Nat}
    (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) :
    ∀ x, x ∈ L ↔ ∃ j < Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p),
      (selectedAt L S p hcover j).eval x = true := by
  classical
  let R : Nat → Finset (Fin n → Bool) :=
    fun j => (residual L S p hcover j).val
  let accepts : Nat → (Fin n → Bool) → Bool :=
    fun j x => (selectedAt L S p hcover j).eval x
  have hinit : R 0 = L := by simp [R, residual]
  have hrec : ∀ j, R (j + 1) =
      (R j).filter fun x => accepts j x = false := by
    intro j
    simpa [R, accepts] using residual_step L S p hcover j
  have hstep : ∀ j, p * (R j).card ≤
      ((R j).filter fun x => accepts j x = true).card := by
    intro j
    let T := residual L S p hcover j
    by_cases hn : T.val.Nonempty
    · exact (chooseCover_spec L S p hcover T.val T.property hn).2.2.2
    · have hT : T.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [R, T, hT]
  have hfinal :
      R (Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p)) = ∅ := by
    exact P01B.cover_sequence_exhausts L p hp hp1 accepts R hinit hrec hstep
  have hsafe : ∀ j x, x ∉ L → accepts j x = false := by
    intro j x hx
    exact chooseCover_safe L S p hcover
      (residual L S p hcover j).val (residual L S p hcover j).property x hx
  exact P01B.selected_predicates_decide_exactly L
    (Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p))
    accepts R hinit hrec hfinal hsafe


theorem selected_sizes_sum_bound {n : Nat}
    (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) :
    ∀ k, ((List.range k).map
      (fun j => (selectedAt L S p hcover j).size)).sum ≤ k * (S + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ]
      simp only [List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      have hsize : (selectedAt L S p hcover k).size ≤ S + 1 := by
        simpa [selectedAt] using chooseCover_size_le L S p hcover
          (residual L S p hcover k).val (residual L S p hcover k).property
      rw [Nat.succ_mul]
      omega

theorem exists_exact_dag {n : Nat}
    (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) :
    ∃ c : Circuit n,
      c.Valid ∧
      c.size ≤ (S + 2) *
        Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p) + 1 ∧
      ∀ x, c.eval x = true ↔ x ∈ L := by
  classical
  let k := Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p)
  let circuits : List (Circuit n) :=
    (List.range k).map (fun j => selectedAt L S p hcover j)
  have hvalid : ∀ c ∈ circuits, c.Valid := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
    exact chooseCover_valid L S p hcover
      (residual L S p hcover j).val (residual L S p hcover j).property
  have hsum :
      (circuits.map Circuit.size).sum ≤ k * (S + 1) := by
    simpa only [circuits, List.map_map, Function.comp_def] using
      selected_sizes_sum_bound L S p hcover k
  have hlen : circuits.length = k := by simp [circuits]
  have hsize : (join circuits).size ≤ (S + 2) * k + 1 := by
    have hbound := join_size_le circuits
    rw [hlen] at hbound
    calc
      (join circuits).size ≤
          (circuits.map Circuit.size).sum + k + 1 := hbound
      _ ≤ k * (S + 1) + k + 1 := by omega
      _ = (S + 2) * k + 1 := by ring
  have hsequence := selected_sequence_decides L S p hp hp1 hcover
  have hsem : ∀ x, (join circuits).eval x = true ↔ x ∈ L := by
    intro x
    have hjoin :
        (join circuits).eval x = true ↔
          ∃ j < k, (selectedAt L S p hcover j).eval x = true := by
      rw [join_eval circuits hvalid x]
      simp [circuits, k]
    exact hjoin.trans (hsequence x).symm
  exact ⟨join circuits, join_valid circuits hvalid, by simpa [k] using hsize,
    hsem⟩

end StandardDAG

theorem solution {n : Nat}
    (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : StandardDAG.Circuit n,
        StandardDAG.CoverSpec L S p T c) :
    (L = ∅ →
      ∃ c : StandardDAG.Circuit n,
        c.Valid ∧ c.size = 1 ∧ ∀ x, c.eval x = false) ∧
    (L.Nonempty →
      ∃ c : StandardDAG.Circuit n,
        c.Valid ∧
        c.size ≤ (S + 2) *
          Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p) + 1 ∧
        ∀ x, c.eval x = true ↔ x ∈ L) := by
  constructor
  · intro hempty
    refine ⟨StandardDAG.falseCircuit, StandardDAG.falseCircuit_valid, ?_, ?_⟩
    · simp [StandardDAG.Circuit.size, StandardDAG.falseCircuit]
    · exact StandardDAG.falseCircuit_eval
  · intro hnonempty
    exact StandardDAG.exists_exact_dag L S p hp hp1 hcover

#print axioms solution
