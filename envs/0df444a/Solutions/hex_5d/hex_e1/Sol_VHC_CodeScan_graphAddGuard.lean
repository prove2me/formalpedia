-- Prove2me | solution 1 for VHC.CodeScan.graphAddGuard
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T20:18:51.702392+00:00
-- url     : https://prove2.me/submissions/daf2a091-82d9-4382-bb6f-77ce9c113577

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan

namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan

namespace VHC.CookGuard
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

-- The right summand consists of the rewind, accept, and reject states.
noncomputable abbrev M : TM A := by
  classical
  exact {
    Q := Q ⊕ Option Bool
    q₀ := .inl D.start
    qaccept := .inr (some true)
    qreject := .inr (some false)
    accept_ne_reject := by simp
    δ := fun q a => match q,a with
      | .inl i,some x => (.inl (D.step i x),some x,.right)
      | .inl i,none => if i ∈ D.accept then (.inr none,none,.left)
                        else (.inr (some false),none,.right)
      | .inr none,some x => (.inr none,some x,.left)
      | .inr none,none => (.inr (some true),none,.right)
      | .inr (some b),t => (.inr (some b),t,.right)
  }

private def scanCfg (q : Q) (l xs : List A) : Cfg A (Q ⊕ Option Bool) :=
  ⟨.inl q,l.map some,(xs.map some).headD none,(xs.map some).tail⟩

private theorem scan (q : Q) (l xs : List A) :
    (M D).run xs.length (scanCfg q l xs) =
      scanCfg (D.evalFrom q xs) (xs.reverse ++ l) [] := by
  induction xs generalizing q l with
  | nil => simp [TM.run]
  | cons x xs ih =>
    have e : (M D).step (scanCfg q l (x::xs)) = scanCfg (D.step q x) (x::l) xs := by
      simp [TM.step,TM.IsHalting,scanCfg,M]
    unfold TM.run
    rw [List.length_cons,Function.iterate_succ_apply,e]
    simpa [TM.run,List.append_assoc] using ih (D.step q x) (x::l)

private def rewindCfg (l : List A) (r : List (Option A)) : Cfg A (Q ⊕ Option Bool) :=
  ⟨.inr none,(l.map some).tail,(l.map some).headD none,r⟩

private def finish (r : List (Option A)) : Cfg A (Q ⊕ Option Bool) :=
  ⟨.inr (some true),[none],r.headD none,r.tail⟩

private theorem rewind (l : List A) (r : List (Option A)) :
    (M D).run (l.length+1) (rewindCfg l r) = finish (l.reverse.map some ++ r) := by
  induction l generalizing r with
  | nil => simp [TM.run,TM.step,TM.IsHalting,rewindCfg,M,finish]
  | cons x l ih =>
    have e : (M D).step (rewindCfg (x::l) r) = rewindCfg l (some x :: r) := by
      cases l <;> simp [TM.step,TM.IsHalting,rewindCfg,M]
    unfold TM.run
    rw [List.length_cons,Function.iterate_succ_apply,e]
    simpa [TM.run,List.append_assoc] using ih (some x :: r)

private theorem output_finish (xs : List A) :
    (M D).output (finish (xs.map some ++ [none])) = xs.map some := by
  have eh : ∀ ys : List A, (ys.map some).dropWhile Option.isNone = ys.map some := by
    intro ys
    cases ys <;> simp
  unfold TM.output finish
  have et : ∀ ys : List A,
      (ys.map some ++ [none]).headD none :: (ys.map some ++ [none]).tail =
      ys.map some ++ [none] := by intro ys; cases ys <;> rfl
  rw [et]
  simp
  rw [← List.map_reverse, eh, List.map_reverse, List.reverse_reverse]

open Classical in
noncomputable def guard (xs : List A) : List A := if D.eval xs ∈ D.accept then xs else []

theorem computes_guard [Fintype A] : PolyTimeComputable (guard D) := by
  classical
  refine ⟨A,inferInstance,Function.Embedding.refl A,Function.Embedding.refl A,M D,4,?_⟩
  intro xs
  simp only [Function.Embedding.coe_refl,List.map_id_fun,id_eq,Function.comp_id]
  have hs := scan D D.start [] xs
  simp only [List.append_nil] at hs
  change (M D).run xs.length ((M D).init xs) = _ at hs
  let n := xs.length
  have bound : n + 1 + (n + 1) ≤ n^4 + 4 := by
    by_cases h : n ≤ 1
    · interval_cases n <;> decide
    · have h2 : 2 ≤ n := by omega
      have h3 : n ≤ n^2 := Nat.le_self_pow (by decide) _
      nlinarith [Nat.mul_le_mul h2 h3, Nat.mul_le_mul h3 h3]
  have combine (a b : ℕ) (c : Cfg A (M D).Q) :
      (M D).run (a+b) c = (M D).run b ((M D).run a c) := by
    rw [Nat.add_comm,TM.run,Function.iterate_add_apply]; rfl
  have pad (t : ℕ) (c : Cfg A (M D).Q) (ht : t ≤ n^4+4)
      (hc : (M D).run t ((M D).init xs) = c) (hh : (M D).IsHalting c) :
      (M D).run (n^4+4) ((M D).init xs) = c := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ht
    rw [hd,combine,hc,CookScan.stable _ _ hh]
  by_cases h : D.evalFrom D.start xs ∈ D.accept
  · have he : (M D).step (scanCfg (D.evalFrom D.start xs) xs.reverse []) =
        rewindCfg xs.reverse [none] := by
      generalize xs.reverse = l
      cases l <;> simp [TM.step,TM.IsHalting,M,scanCfg,rewindCfg,h]
    have hr := rewind D xs.reverse [none]
    simp only [List.length_reverse,List.reverse_reverse] at hr
    have hall : (M D).run (n+1+(n+1)) ((M D).init xs) = finish (xs.map some ++ [none]) := by
      rw [combine (n+1) (n+1) ((M D).init xs), combine n 1 ((M D).init xs),hs]
      exact (congrArg ((M D).run (n+1)) he).trans hr
    have hf := pad _ _ bound hall (Or.inl rfl)
    unfold TM.HaltsWithin
    change (M D).IsHalting ((M D).run (n^4+4) _) ∧ (M D).output ((M D).run (n^4+4) _) = _
    rw [hf, output_finish]
    exact ⟨Or.inl rfl,by simp [guard,DFA.eval,h]⟩
  · let reject : Cfg A (Q ⊕ Option Bool) := ⟨.inr (some false),none :: xs.reverse.map some,none,[]⟩
    have he : (M D).step (scanCfg (D.evalFrom D.start xs) xs.reverse []) = reject := by
      simp [TM.step,TM.IsHalting,M,scanCfg,reject,h]
    have hall : (M D).run (n+1) ((M D).init xs) = reject := by rw [combine,hs]; exact he
    have hf := pad _ _ (by omega) hall (Or.inr rfl)
    unfold TM.HaltsWithin
    change (M D).IsHalting ((M D).run (n^4+4) _) ∧ (M D).output ((M D).run (n^4+4) _) = _
    rw [hf]
    exact ⟨Or.inr rfl,by simp [guard,DFA.eval,h,TM.output,reject]⟩

end VHC.CookGuard

namespace VHC.CodeScan
open CookPvsNP

/-- A single Cook transducer returns every well-formed word unchanged and
returns the empty word on every malformed input. -/
theorem encodedGuard {α : Type} [Code α] [HasReader α] :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x) = Code.code x) ∧
      ∀ s, (¬ ∃ x : α, s = Code.code x) → f s = [] := by
  let p := HasReader.reader (α := α)
  let D := dfa p
  have eqn := dfa_codes p
  classical
  refine ⟨CookGuard.guard D, CookGuard.computes_guard _, ?_, ?_⟩
  · intro x
    have h : Code.code x ∈ D.accepts := by rw [← eqn]; exact ⟨x,rfl⟩
    exact if_pos h
  · intro s h
    have hn : s ∉ D.accepts := by
      rw [← eqn]
      rintro ⟨x,rfl⟩
      exact h ⟨x,rfl⟩
    exact if_neg hn

theorem graphAddGuard :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, f (Code.code x) = Code.code x) ∧
      ∀ s, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s = Code.code x) → f s = [] :=
  encodedGuard

end VHC.CodeScan

theorem solution : ∃ f : List VHC.Sym → List VHC.Sym, CookPvsNP.PolyTimeComputable f ∧ (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, f (VHC.Code.code x) = VHC.Code.code x) ∧ ∀ s, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s = VHC.Code.code x) → f s = [] := VHC.CodeScan.graphAddGuard
