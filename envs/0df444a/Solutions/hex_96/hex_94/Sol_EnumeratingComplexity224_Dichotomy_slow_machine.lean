-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.slow_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:46.271387+00:00
-- url     : https://prove2.me/submissions/c4cbcdc6-c8df-4573-b578-1d88087e88b1

import Theorems.hex_3c.hex_ab.Thm_EnumeratingComplexity224_Dichotomy_history_computable

open EnumeratingComplexity224.Dichotomy

namespace EC224D2

abbrev St := ℕ × ℕ × List Bool × List Bool × List ℕ
abbrev Tab' := List (List Bool × (List ℕ × Bool × Bool × Bool))

def bitStep (x : Bool × ℕ) : ℕ := 2 * x.2 + (if x.1 then 1 else 0)

def fromBits (l : List Bool) : ℕ := l.foldr (fun b acc => bitStep (b, acc)) 0

def dk (y : Word) : ℕ :=
  fromBits ((y.drop ((y.takeWhile id).length + 1)).take (y.takeWhile id).length)

def dl (y : Word) : ℕ :=
  fromBits (y.drop ((y.takeWhile id).length + 1 + (y.takeWhile id).length))

def convRow (r : Word × SlowState) : List Bool × (List ℕ × Bool × Bool × Bool) :=
  (r.1, (r.2.1.sort (· ≤ ·), r.2.2))

def conv (b : Table) : Tab' := b.map convRow

def posStep (u : Word) (x : (List Bool × (List ℕ × Bool × Bool × Bool)) × List ℕ) : List ℕ :=
  if u = x.1.1 then x.1.2.1 else x.2

def posList (u : Word) (b : Tab') : List ℕ := b.foldr (fun r acc => posStep u (r, acc)) []

def decTab (n : ℕ) : Tab' := (Encodable.decode (α := Tab') n).getD []

def Pfun (m p : Machine) (x : Word × Word) : List ℕ :=
  posList x.2 (decTab (Encodable.encode (history m p (dk x.1) (dl x.1) x.2.length)))

def dec (n : ℕ) : St := (Encodable.decode (α := St) n).getD (0, 0, [], [], [])

def stepI (z : St × ℕ × List ℕ) : ℕ :=
  if z.1.1 = 0 then Nat.pair 4 (Nat.pair 0 (Encodable.encode ((1, 0, [], [], []) : St)))
  else if z.1.1 = 1 then
    (if z.2.1 = 0 then Nat.pair 0 (Nat.pair (Encodable.encode ((2, 0, z.1.2.2.1, [], []) : St)) 0)
     else Nat.pair 4 (Nat.pair (z.1.2.1 + 1)
       (Encodable.encode ((1, z.1.2.1 + 1, z.1.2.2.1 ++ [decide (z.2.1 = 2)], [], []) : St))))
  else if z.1.1 = 2 then Nat.pair 2 (Encodable.encode ((3, 0, z.1.2.2.1, z.1.2.2.2.1, []) : St))
  else if z.1.1 = 3 then
    Nat.pair 0 (Nat.pair (Encodable.encode
      ((4, 0, z.1.2.2.1, z.1.2.2.2.1 ++ [decide (z.2.1 = 1)], z.2.2) : St)) 0)
  else if z.1.2.2.2.2 = [] then
    Nat.pair 0 (Nat.pair (Encodable.encode ((2, 0, z.1.2.2.1, z.1.2.2.2.1, []) : St)) 0)
  else Nat.pair 1 (Nat.pair z.1.2.2.2.2.headI
    (Nat.pair (Encodable.encode ((4, 0, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.tail) : St)) 0))

def ext (c : ℕ) : Word × Word :=
  ((dec c.unpair.1).2.2.1, (dec c.unpair.1).2.2.2.1 ++ [decide (c.unpair.2 = 1)])

def T (m p : Machine) (c : ℕ) : ℕ := stepI (dec c.unpair.1, c.unpair.2, Pfun m p (ext c))

theorem primrec_fromBits : Primrec fromBits := by
  have h : Primrec₂ (fun (_ : List Bool) (x : Bool × ℕ) => bitStep x) := by
    apply Primrec₂.mk
    unfold bitStep
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0))
  have := Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => 0) Primrec.id
    (Primrec.const 0) h
  exact this

theorem primrec_tw : Primrec (fun y : Word => (y.takeWhile id).length) :=
  Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)

theorem primrec_dk : Primrec dk := by
  unfold dk
  exact primrec_fromBits.comp (Primrec.list_take.comp primrec_tw
    (Primrec.list_drop.comp (Primrec.succ.comp primrec_tw) Primrec.id))

theorem primrec_dl : Primrec dl := by
  unfold dl
  exact primrec_fromBits.comp (Primrec.list_drop.comp
    (Primrec.nat_add.comp (Primrec.succ.comp primrec_tw) primrec_tw) Primrec.id)

theorem primrec_posList : Primrec₂ posList := by
  have h : Primrec₂ (fun (a : Word × Tab') (x : (List Bool × (List ℕ × Bool × Bool × Bool)) × List ℕ) =>
      posStep a.1 x) := by
    apply Primrec₂.mk
    unfold posStep
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (f := fun a : Word × Tab' => a.2) (g := fun _ => []) Primrec.snd
    (Primrec.const []) h

theorem primrec_decTab : Primrec decTab :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : Tab'))

theorem primrec_dec : Primrec dec :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem computable_Pfun (m p : Machine) : Computable (Pfun m p) := by
  have hH := history_computable m p
  have h1 : Computable (fun x : Word × Word =>
      Encodable.encode (history m p (dk x.1) (dl x.1) x.2.length)) := by
    have h2 : Computable (fun x : Word × Word => (dk x.1, dl x.1, x.2.length)) :=
      Computable.pair (primrec_dk.to_comp.comp Computable.fst)
        (Computable.pair (primrec_dl.to_comp.comp Computable.fst)
          ((Primrec.list_length (α := Bool)).to_comp.comp Computable.snd))
    exact hH.comp h2
  exact primrec_posList.to_comp.comp Computable.snd (primrec_decTab.to_comp.comp h1)

theorem primrec_stepI : Primrec stepI := by
  unfold stepI
  have encSt : Primrec (fun s : St => Encodable.encode s) := Primrec.encode
  have tag : Primrec (fun z : St × ℕ × List ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have fi : Primrec (fun z : St × ℕ × List ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have fy : Primrec (fun z : St × ℕ × List ℕ => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have fu : Primrec (fun z : St × ℕ × List ℕ => z.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have fL : Primrec (fun z : St × ℕ × List ℕ => z.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have fv : Primrec (fun z : St × ℕ × List ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
  have fP : Primrec (fun z : St × ℕ × List ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
  have mk : ∀ {f0 f1 : St × ℕ × List ℕ → ℕ} {f2 f3 : St × ℕ × List ℕ → List Bool}
      {f4 : St × ℕ × List ℕ → List ℕ}, Primrec f0 → Primrec f1 → Primrec f2 → Primrec f3 →
      Primrec f4 → Primrec (fun z => Encodable.encode ((f0 z, f1 z, f2 z, f3 z, f4 z) : St)) := by
    intro f0 f1 f2 f3 f4 h0 h1 h2 h3 h4
    exact encSt.comp (Primrec.pair h0 (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 h4))))
  have np := Primrec₂.natPair
  have c0 : ∀ n : ℕ, Primrec (fun _ : St × ℕ × List ℕ => n) := fun n => Primrec.const n
  have cL : Primrec (fun _ : St × ℕ × List ℕ => ([] : List Bool)) := Primrec.const _
  have cN : Primrec (fun _ : St × ℕ × List ℕ => ([] : List ℕ)) := Primrec.const _
  have eqc : ∀ {f : St × ℕ × List ℕ → ℕ} (n : ℕ), Primrec f → PrimrecPred (fun z => f z = n) :=
    fun n hf => Primrec.eq.comp hf (Primrec.const n)
  have bit : ∀ n : ℕ, Primrec (fun z : St × ℕ × List ℕ => [decide (z.2.1 = n)]) := by
    intro n
    exact Primrec.list_cons.comp (PrimrecPred.decide (eqc n fv)) (Primrec.const [])
  refine Primrec.ite (eqc 0 tag) (np.comp (c0 4) (np.comp (c0 0) (mk (c0 1) (c0 0) cL cL cN))) ?_
  refine Primrec.ite (eqc 1 tag) ?_ ?_
  · refine Primrec.ite (eqc 0 fv) (np.comp (c0 0) (np.comp (mk (c0 2) (c0 0) fy cL cN) (c0 0))) ?_
    exact np.comp (c0 4) (np.comp (Primrec.succ.comp fi)
      (mk (c0 1) (Primrec.succ.comp fi) (Primrec.list_append.comp fy (bit 2)) cL cN))
  refine Primrec.ite (eqc 2 tag) (np.comp (c0 2) (mk (c0 3) (c0 0) fy fu cN)) ?_
  refine Primrec.ite (eqc 3 tag)
    (np.comp (c0 0) (np.comp (mk (c0 4) (c0 0) fy (Primrec.list_append.comp fu (bit 1)) fP) (c0 0))) ?_
  refine Primrec.ite (Primrec.eq.comp fL (Primrec.const [])) ?_ ?_
  · exact np.comp (c0 0) (np.comp (mk (c0 2) (c0 0) fy fu cN) (c0 0))
  · exact np.comp (c0 1) (np.comp (Primrec.list_headI.comp fL)
      (np.comp (mk (c0 4) (c0 0) fy fu (Primrec.list_tail.comp fL)) (c0 0)))

theorem primrec_ext : Primrec ext := by
  unfold ext
  have hd : Primrec (fun c : ℕ => dec c.unpair.1) := primrec_dec.comp (Primrec.fst.comp Primrec.unpair)
  exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd)))
    (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hd))))
      (Primrec.list_cons.comp (PrimrecPred.decide (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.const 1))) (Primrec.const [])))

theorem computable_T (m p : Machine) : Computable (T m p) := by
  unfold T
  exact primrec_stepI.to_comp.comp (Computable.pair
    ((primrec_dec.comp (Primrec.fst.comp Primrec.unpair)).to_comp)
    (Computable.pair (Primrec.snd.comp Primrec.unpair).to_comp
      ((computable_Pfun m p).comp primrec_ext.to_comp)))

theorem exists_code_T (m p : Machine) : ∃ q : Machine, q.eval = fun n => Part.some (T m p n) := by
  apply Nat.Partrec.Code.exists_code.1
  have := (computable_T m p)
  exact Partrec.nat_iff.1 this

end EC224D2

namespace EC224D2

theorem fromBits_cons (b : Bool) (l : List Bool) :
    fromBits (b :: l) = 2 * fromBits l + (if b then 1 else 0) := rfl

theorem fromBits_range (k : ℕ) : ∀ n : ℕ, fromBits ((List.range k).map n.testBit) = n % 2 ^ k := by
  induction k with
  | zero => intro n; simp [fromBits, Nat.mod_one]
  | succ k ih =>
    intro n
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hf : (n.testBit ∘ Nat.succ) = (n / 2).testBit := by
      funext i; simp [Function.comp, Nat.testBit_div_two]
    rw [hf, fromBits_cons, ih, Nat.testBit_zero, pow_succ, mul_comm (2 ^ k) 2, Nat.mod_mul]
    have h2 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : n % 2 = 1
    · simp [h]; omega
    · have h0 : n % 2 = 0 := by omega
      simp [h0]

theorem fromBits_binary (n : ℕ) : fromBits (binary n) = n := by
  unfold binary
  split_ifs with h
  · subst h; rfl
  · rw [fromBits_range, Nat.mod_eq_of_lt (Nat.lt_size_self n)]

theorem takeWhile_rep (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).takeWhile id = List.replicate n true := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem drop_rep (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).drop (n + 1) = rest := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

theorem pair_split (k l : ℕ) : pairInput k l =
    List.replicate (binary k).length true ++ false :: (binary k ++ binary l) := by
  simp only [pairInput, List.append_assoc, List.cons_append, List.nil_append]

theorem dk_pair (k l : ℕ) : dk (pairInput k l) = k := by
  unfold dk
  rw [pair_split, takeWhile_rep, List.length_replicate, drop_rep, List.take_left, fromBits_binary]

theorem dl_pair (k l : ℕ) : dl (pairInput k l) = l := by
  unfold dl
  rw [pair_split, takeWhile_rep, List.length_replicate, ← List.drop_drop, drop_rep,
    List.drop_left, fromBits_binary]

theorem encode_conv (b : Table) : Encodable.encode b = Encodable.encode (conv b) := by
  induction b with
  | nil => rfl
  | cons r b ih =>
    simp only [conv, List.map_cons] at ih ⊢
    rw [Encodable.encode_list_cons, Encodable.encode_list_cons, ih]
    congr 2

theorem posList_conv (u : Word) (b : Table) :
    posList u (conv b) = (position (lookup u b)).sort (· ≤ ·) := by
  induction b with
  | nil => simp [posList, conv, lookup, position]
  | cons r b ih =>
    obtain ⟨v, s⟩ := r
    simp only [conv, List.map_cons, posList, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [posStep, convRow, lookup]
    by_cases h : u = v <;> simp [h, position]

theorem Pfun_eq (m p : Machine) (k l : ℕ) (u : Word) :
    Pfun m p (pairInput k l, u) = (position (lookup u (history m p k l u.length))).sort (· ≤ ·) := by
  unfold Pfun
  simp only [dk_pair, dl_pair]
  rw [encode_conv]
  unfold decTab
  rw [Encodable.encodek]
  simp only [Option.getD_some]
  exact posList_conv u _

def applyInstr (p y : Word) (w : Tape) (s : Configuration) (instruction : ℕ) : Configuration :=
  let tag := instruction.unpair.1
  let data := instruction.unpair.2
  match tag with
  | 0 => { s with control := data, fuel := 0 }
  | 1 => { s with control := data.unpair.2, fuel := 0,
                  printed := insert data.unpair.1 s.printed }
  | 2 => { s with control := Nat.pair data (if w s.head then 1 else 0),
                  fuel := 0, head := s.head + 1 }
  | 3 => { s with control := Nat.pair data.unpair.2 (paddedRead p data.unpair.1),
                  fuel := 0 }
  | 4 => { s with control := Nat.pair data.unpair.2 (paddedRead y data.unpair.1),
                  fuel := 0 }
  | _ => { s with fuel := 0 }

theorem applyInstr_fuel (p y : Word) (w : Tape) (s : Configuration) (f i : ℕ) :
    applyInstr p y w { s with fuel := f } i = applyInstr p y w s i := by
  rfl

theorem applyInstr_fuel_zero (p y : Word) (w : Tape) (s : Configuration) (i : ℕ) :
    (applyInstr p y w s i).fuel = 0 := by
  unfold applyInstr
  dsimp only
  generalize (Nat.unpair i).1 = tg
  rcases tg with _ | _ | _ | _ | _ | tg <;> rfl

theorem applyInstr_printed (p y : Word) (w : Tape) (s : Configuration) (i : ℕ) :
    s.printed ⊆ (applyInstr p y w s i).printed := by
  unfold applyInstr
  dsimp only
  generalize (Nat.unpair i).1 = tg
  rcases tg with _ | _ | _ | _ | _ | tg <;> simp [Finset.subset_insert]

theorem conf_eta (c : Configuration) (h : c.fuel = 0) : c = { c with fuel := 0 } := by
  cases c; simp at h; subst h; rfl

theorem step_none (m : Machine) (p y : Word) (w : Tape) (s : Configuration)
    (h : m.evaln (s.fuel + 1) s.control = none) :
    machineStep m p y w s = { s with fuel := s.fuel + 1 } := by
  unfold machineStep; rw [h]

theorem step_some (m : Machine) (p y : Word) (w : Tape) (s : Configuration) (i : ℕ)
    (h : m.evaln (s.fuel + 1) s.control = some i) :
    machineStep m p y w s = applyInstr p y w s i := by
  unfold machineStep; rw [h]; rfl

def MStep (f : ℕ →. ℕ) (p y : Word) (w : Tape) (s s' : Configuration) : Prop :=
  ∃ i ∈ f s.control, s' = applyInstr p y w s i

def MReach (f : ℕ →. ℕ) (p y : Word) (w : Tape) : Configuration → Configuration → Prop :=
  Relation.ReflTransGen (MStep f p y w)

theorem run_reach (m : Machine) (p y : Word) (w : Tape) :
    ∀ t, ∃ s, MReach m.eval p y w default s ∧
      machineRun m p y w t = { s with fuel := (machineRun m p y w t).fuel } := by
  intro t
  induction t with
  | zero => exact ⟨default, Relation.ReflTransGen.refl, rfl⟩
  | succ t ih =>
    obtain ⟨s, hs, heq⟩ := ih
    simp only [machineRun]
    set c := machineRun m p y w t with hc
    cases h : m.evaln (c.fuel + 1) c.control with
    | none =>
      refine ⟨s, hs, ?_⟩
      rw [step_none m p y w c h]
      rw [heq]
    | some i =>
      have hcs : c.control = s.control := by rw [heq]
      refine ⟨applyInstr p y w s i, Relation.ReflTransGen.tail hs ⟨i, ?_, rfl⟩, ?_⟩
      · rw [← hcs]; exact Nat.Partrec.Code.evaln_sound h
      · rw [step_some m p y w c i h, applyInstr_fuel_zero]
        rw [heq, applyInstr_fuel]
        exact conf_eta _ (applyInstr_fuel_zero _ _ _ _ _)

theorem run_stall (m : Machine) (p y : Word) (w : Tape) (t : ℕ) (s : Configuration)
    (hs : machineRun m p y w t = s) (h0 : s.fuel = 0) :
    ∀ f, (∀ f' < f, m.evaln (f' + 1) s.control = none) →
      machineRun m p y w (t + f) = { s with fuel := f } := by
  intro f
  induction f with
  | zero => intro _; simp only [Nat.add_zero, hs]; exact conf_eta s h0
  | succ f ih =>
    intro hf
    have := ih (fun f' hf' => hf f' (by omega))
    rw [← Nat.add_assoc]
    simp only [machineRun]
    rw [this, step_none]
    · simpa using hf f (by omega)

theorem reach_run (m : Machine) (p y : Word) (w : Tape) (s : Configuration)
    (hs : MReach m.eval p y w default s) :
    s.fuel = 0 ∧ ∃ t, machineRun m p y w t = s := by
  induction hs with
  | refl => exact ⟨rfl, 0, rfl⟩
  | @tail b c _ hst ih =>
    obtain ⟨hb0, t, ht⟩ := ih
    obtain ⟨i, hi, rfl⟩ := hst
    refine ⟨applyInstr_fuel_zero _ _ _ _ _, ?_⟩
    have hex : ∃ f, ∃ j, m.evaln (f + 1) b.control = some j := by
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hi
      cases k with
      | zero => simp [Nat.Partrec.Code.evaln] at hk
      | succ k => exact ⟨k, i, hk⟩
    classical
    let f := Nat.find hex
    obtain ⟨j, hj⟩ := Nat.find_spec hex
    have hmin : ∀ f' < f, m.evaln (f' + 1) b.control = none := by
      intro f' hf'
      have := Nat.find_min hex hf'
      cases h : m.evaln (f' + 1) b.control with
      | none => rfl
      | some j' => exact absurd ⟨j', h⟩ this
    have hji : j = i := by
      have := Nat.Partrec.Code.evaln_sound hj
      exact Part.mem_unique this hi
    subst hji
    refine ⟨t + f + 1, ?_⟩
    simp only [machineRun]
    rw [run_stall m p y w t b ht hb0 f hmin, step_some m p y w _ j (by simpa using hj),
      applyInstr_fuel]

theorem enumerated_eq_reach (m : Machine) (p y : Word) (w : Tape) :
    enumerated m p y w = {n | ∃ s, MReach m.eval p y w default s ∧ n ∈ s.printed} := by
  ext n
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, heq⟩ := run_reach m p y w t
    refine ⟨s, hs, ?_⟩
    unfold stageOutput at ht
    rw [heq] at ht
    exact ht
  · rintro ⟨s, hs, hn⟩
    obtain ⟨_, t, ht⟩ := reach_run m p y w s hs
    exact ⟨t, by unfold stageOutput; rw [ht]; exact hn⟩

def mrun (F : ℕ → ℕ) (p y : Word) (w : Tape) : ℕ → Configuration
  | 0 => default
  | j + 1 => applyInstr p y w (mrun F p y w j) (F (mrun F p y w j).control)

theorem reach_iff_mrun (F : ℕ → ℕ) (p y : Word) (w : Tape) (s : Configuration) :
    MReach (fun n => Part.some (F n)) p y w default s ↔ ∃ j, s = mrun F p y w j := by
  constructor
  · intro hs
    induction hs with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hst ih =>
      obtain ⟨j, rfl⟩ := ih
      obtain ⟨i, hi, rfl⟩ := hst
      rw [Part.mem_some_iff] at hi
      exact ⟨j + 1, by rw [hi]; rfl⟩
  · rintro ⟨j, rfl⟩
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      exact Relation.ReflTransGen.tail ih ⟨_, Part.mem_some _, rfl⟩

theorem enumerated_eq_mrun (q : Machine) (F : ℕ → ℕ) (hq : q.eval = fun n => Part.some (F n))
    (p y : Word) (w : Tape) :
    enumerated q p y w = {n | ∃ j, n ∈ (mrun F p y w j).printed} := by
  rw [enumerated_eq_reach, hq]
  ext n
  simp only [Set.mem_ofPred_eq, reach_iff_mrun]
  constructor
  · rintro ⟨s, ⟨j, rfl⟩, hn⟩; exact ⟨j, hn⟩
  · rintro ⟨j, hn⟩; exact ⟨_, ⟨j, rfl⟩, hn⟩

theorem mrun_mono (F : ℕ → ℕ) (p y : Word) (w : Tape) {i j : ℕ} (h : i ≤ j) :
    (mrun F p y w i).printed ⊆ (mrun F p y w j).printed := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (applyInstr_printed _ _ _ _ _)

end EC224D2

namespace EC224D2

def cfg (c h : ℕ) (P : Finset ℕ) : Configuration :=
  { control := c, fuel := 0, head := h, printed := P }

theorem default_cfg : (default : Configuration) = cfg 0 0 ∅ := rfl

theorem cfg_control (c h : ℕ) (P : Finset ℕ) : (cfg c h P).control = c := rfl

theorem ap0 (p y : Word) (w : Tape) (c h d : ℕ) (P : Finset ℕ) :
    applyInstr p y w (cfg c h P) (Nat.pair 0 d) = cfg d h P := by
  simp [applyInstr, cfg, Nat.unpair_pair]

theorem ap1 (p y : Word) (w : Tape) (c h n d : ℕ) (P : Finset ℕ) :
    applyInstr p y w (cfg c h P) (Nat.pair 1 (Nat.pair n d)) = cfg d h (insert n P) := by
  simp [applyInstr, cfg, Nat.unpair_pair]

theorem ap2 (p y : Word) (w : Tape) (c h d : ℕ) (P : Finset ℕ) :
    applyInstr p y w (cfg c h P) (Nat.pair 2 d) =
      cfg (Nat.pair d (if w h then 1 else 0)) (h + 1) P := by
  simp only [applyInstr, cfg, Nat.unpair_pair]
  by_cases hw : w h = true <;> simp [hw]

theorem ap4 (p y : Word) (w : Tape) (c h i d : ℕ) (P : Finset ℕ) :
    applyInstr p y w (cfg c h P) (Nat.pair 4 (Nat.pair i d)) =
      cfg (Nat.pair d (paddedRead y i)) h P := by
  simp [applyInstr, cfg, Nat.unpair_pair]

theorem T_ctl (m p : Machine) (s : St) (v : ℕ) :
    T m p (Nat.pair (Encodable.encode s) v) =
      stepI (s, v, Pfun m p (s.2.2.1, s.2.2.2.1 ++ [decide (v = 1)])) := by
  simp [T, ext, dec, Nat.unpair_pair, Encodable.encodek]

theorem enc_init : Nat.pair (Encodable.encode ((0, 0, [], [], []) : St)) 0 = 0 := by
  simp [Encodable.encode_prod_val, Nat.pair]

theorem mrun_succ (F : ℕ → ℕ) (p y : Word) (w : Tape) (j : ℕ) :
    mrun F p y w (j + 1) = applyInstr p y w (mrun F p y w j) (F (mrun F p y w j).control) := rfl

theorem paddedRead_lt (y : Word) (i : ℕ) (hi : i < y.length) :
    paddedRead y i ≠ 0 ∧ y.take i ++ [decide (paddedRead y i = 2)] = y.take (i + 1) := by
  unfold paddedRead
  rw [List.getElem?_eq_getElem hi, List.take_add_one, List.getElem?_eq_getElem hi]
  cases h : y[i] <;> simp

theorem paddedRead_len (y : Word) : paddedRead y y.length = 0 := by
  simp [paddedRead]

section traj
variable (m p : Machine) (k l : ℕ) (w : Tape)

def R (j : ℕ) : Configuration := mrun (T m p) [] (pairInput k l) w j

theorem aux_phase : ∀ i ≤ (pairInput k l).length,
    R m p k l w (i + 1) = cfg (Nat.pair (Encodable.encode
      ((1, i, (pairInput k l).take i, [], []) : St)) (paddedRead (pairInput k l) i)) 0 ∅ := by
  intro i
  induction i with
  | zero =>
    intro _
    unfold R
    rw [mrun_succ]
    simp only [mrun, default_cfg]
    rw [cfg_control]
    rw [← enc_init, T_ctl]
    simp only [stepI, if_pos]
    have := ap4 [] (pairInput k l) w 0 0 0 (Encodable.encode ((1, 0, [], [], []) : St)) ∅
    simpa [cfg, Nat.pair] using this
  | succ i ih =>
    intro hi
    have hi' : i < (pairInput k l).length := by omega
    obtain ⟨hne, htake⟩ := paddedRead_lt _ i hi'
    have h1 := ih (by omega)
    unfold R at h1 ⊢
    rw [mrun_succ, h1]
    rw [cfg_control]
    rw [T_ctl]
    simp only [stepI, hne, if_false, htake]
    simp only [show ((1 : ℕ) = 0) = False from by decide, if_false, if_true]
    exact ap4 [] (pairInput k l) w _ 0 (i + 1) _ ∅

theorem aux_end : R m p k l w ((pairInput k l).length + 2) =
    cfg (Nat.pair (Encodable.encode ((2, 0, pairInput k l, [], []) : St)) 0) 0 ∅ := by
  have h1 := aux_phase m p k l w (pairInput k l).length le_rfl
  unfold R at h1 ⊢
  rw [mrun_succ, h1]
  simp only [cfg]
  rw [T_ctl, paddedRead_len, List.take_length]
  simp only [stepI]
  simp only [show ((1 : ℕ) = 0) = False from by decide, if_false, if_true]
  exact ap0 [] (pairInput k l) w _ 0 _ ∅

def pos (t : ℕ) : Finset ℕ := position (slowState m p k l t w)

def Qr : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => Qr t ∪ pos m p k l w (t + 1)

theorem pos_zero : pos m p k l w 0 = ∅ := by
  simp [pos, slowState, history, tapePrefix, lookup, position]

theorem printing (u : Word) (h : ℕ) : ∀ (L : List ℕ) (X : Finset ℕ) (J : ℕ),
    R m p k l w J = cfg (Nat.pair (Encodable.encode ((4, 0, pairInput k l, u, L) : St)) 0) h X →
    R m p k l w (J + L.length + 1) =
      cfg (Nat.pair (Encodable.encode ((2, 0, pairInput k l, u, []) : St)) 0) h (X ∪ L.toFinset) := by
  intro L
  induction L with
  | nil =>
    intro X J hJ
    unfold R at hJ ⊢
    rw [List.length_nil, Nat.add_zero, mrun_succ, hJ]
    rw [cfg_control]
    rw [T_ctl]
    simp only [stepI]
    simp only [show ((4 : ℕ) = 0) = False from by decide, show ((4 : ℕ) = 1) = False from by decide,
      show ((4 : ℕ) = 2) = False from by decide, show ((4 : ℕ) = 3) = False from by decide,
      if_false, if_true, List.toFinset_nil, Finset.union_empty]
    exact ap0 [] (pairInput k l) w _ h _ X
  | cons n L ih =>
    intro X J hJ
    have hstep : R m p k l w (J + 1) =
        cfg (Nat.pair (Encodable.encode ((4, 0, pairInput k l, u, L) : St)) 0) h (insert n X) := by
      unfold R at hJ ⊢
      rw [mrun_succ, hJ]
      rw [cfg_control]
      rw [T_ctl]
      simp only [stepI]
      simp only [show ((4 : ℕ) = 0) = False from by decide, show ((4 : ℕ) = 1) = False from by decide,
        show ((4 : ℕ) = 2) = False from by decide, show ((4 : ℕ) = 3) = False from by decide,
        if_false, reduceCtorEq, List.headI_cons, List.tail_cons]
      exact ap1 [] (pairInput k l) w _ h n _ X
    have := ih (insert n X) (J + 1) hstep
    have hX : insert n X ∪ L.toFinset = X ∪ (n :: L).toFinset := by
      ext a; simp
    rw [show J + (n :: L).length + 1 = J + 1 + L.length + 1 by simp; omega, this, hX]

theorem tapePrefix_succ (t : ℕ) : tapePrefix w (t + 1) = tapePrefix w t ++ [w t] := by
  simp [tapePrefix, List.range_succ]

theorem stage_traj : ∀ t : ℕ, ∃ J, t ≤ J ∧ R m p k l w J =
    cfg (Nat.pair (Encodable.encode ((2, 0, pairInput k l, tapePrefix w t, []) : St)) 0) t
      (Qr m p k l w t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨(pairInput k l).length + 2, by omega, ?_⟩
    rw [aux_end]
    simp [tapePrefix, Qr]
  | succ t ih =>
    obtain ⟨J, hJt, hJ⟩ := ih
    have h1 : R m p k l w (J + 1) =
        cfg (Nat.pair (Encodable.encode ((3, 0, pairInput k l, tapePrefix w t, []) : St))
          (if w t then 1 else 0)) (t + 1) (Qr m p k l w t) := by
      unfold R at hJ ⊢
      rw [mrun_succ, hJ]
      rw [cfg_control]
      rw [T_ctl]
      simp only [stepI]
      simp only [show ((2 : ℕ) = 0) = False from by decide, show ((2 : ℕ) = 1) = False from by decide,
        if_false, if_true]
      exact ap2 [] (pairInput k l) w _ t _ _
    set L := (pos m p k l w (t + 1)).sort (· ≤ ·) with hL
    have h2 : R m p k l w (J + 1 + 1) =
        cfg (Nat.pair (Encodable.encode ((4, 0, pairInput k l, tapePrefix w (t + 1), L) : St)) 0)
          (t + 1) (Qr m p k l w t) := by
      unfold R at h1 ⊢
      rw [mrun_succ, h1]
      rw [cfg_control]
      rw [T_ctl]
      have hb : decide ((if w t then 1 else 0) = 1) = w t := by cases w t <;> simp
      rw [hb, ← tapePrefix_succ]
      have hP : Pfun m p (pairInput k l, tapePrefix w (t + 1)) = L := by
        rw [Pfun_eq, hL]
        simp [pos, slowState, tapePrefix]
      simp only [stepI]
      simp only [show ((3 : ℕ) = 0) = False from by decide, show ((3 : ℕ) = 1) = False from by decide,
        show ((3 : ℕ) = 2) = False from by decide, if_false, if_true, hb, hP]
      rw [ap0, tapePrefix_succ]
    have h3 := printing m p k l w (tapePrefix w (t + 1)) (t + 1) L (Qr m p k l w t) (J + 1 + 1) h2
    refine ⟨J + 1 + 1 + L.length + 1, by omega, ?_⟩
    have hQ : Qr m p k l w t ∪ L.toFinset = Qr m p k l w (t + 1) := by
      simp [Qr, hL, Finset.sort_toFinset]
    rw [h3, hQ]

theorem mem_Qr (n t : ℕ) (h : n ∈ Qr m p k l w t) : ∃ s, n ∈ pos m p k l w s := by
  induction t with
  | zero => simp [Qr] at h
  | succ t ih =>
    simp only [Qr, Finset.mem_union] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨_, h⟩

theorem pos_sub_Qr (t : ℕ) : pos m p k l w t ⊆ Qr m p k l w t := by
  cases t with
  | zero => simp [pos_zero]
  | succ t => simp [Qr]

end traj

theorem slow_machine_main (m p : Machine) :
    ∃ q : Machine, ∀ (k l : ℕ) (w : Tape),
      enumerated q [] (pairInput k l) w = slowOutput m p k l w := by
  obtain ⟨q, hq⟩ := exists_code_T m p
  refine ⟨q, fun k l w => ?_⟩
  rw [enumerated_eq_mrun q (T m p) hq]
  ext n
  simp only [Set.mem_ofPred_eq, slowOutput]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨J, hJ, hRJ⟩ := stage_traj m p k l w j
    have := mrun_mono (T m p) [] (pairInput k l) w hJ hj
    change n ∈ (R m p k l w J).printed at this
    rw [hRJ] at this
    exact mem_Qr m p k l w n j this
  · rintro ⟨t, ht⟩
    obtain ⟨J, _, hRJ⟩ := stage_traj m p k l w t
    refine ⟨J, ?_⟩
    change n ∈ (R m p k l w J).printed
    rw [hRJ]
    exact pos_sub_Qr m p k l w t ht

end EC224D2

theorem solution (m p : Machine) :
    ∃ q : Machine, ∀ (k l : ℕ) (w : Tape),
      enumerated q [] (pairInput k l) w = slowOutput m p k l w :=
  EC224D2.slow_machine_main m p
