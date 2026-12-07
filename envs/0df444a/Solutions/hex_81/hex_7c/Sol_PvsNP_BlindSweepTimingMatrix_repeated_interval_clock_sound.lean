-- Prove2me | solution 1 for PvsNP.BlindSweepTimingMatrix.repeated_interval_clock_sound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T09:00:51.524484+00:00
-- url     : https://prove2.me/submissions/91b6935a-274b-406c-b982-6960282af253

import Definitions.hex_f0.hex_28.Def_PvsNP_BlindSweepTimingMatrix

set_option autoImplicit false

open PvsNP.BlindSweepTimingMatrix

namespace PvsNP.BlindSweepTimingMatrix

theorem leaves_positive {Q A : Type} {row : Q → A → Tick Q} {letter : A}
    {start port : Q} {ticks : ℕ} (h : Leaves row letter start port ticks) : 0 < ticks := by
  cases h <;> omega

theorem leaveWithin_eq_some {Q A : Type} (row : Q → A → Tick Q) (letter : A)
    (fuel : ℕ) (start port : Q) (ticks : ℕ) :
    leaveWithin row letter fuel start = some (port,ticks) ↔
      Leaves row letter start port ticks ∧ ticks ≤ fuel := by
  induction fuel generalizing start port ticks with
  | zero =>
    constructor
    · simp [leaveWithin]
    · rintro ⟨path,h⟩
      have := leaves_positive path
      omega
  | succ fuel ih =>
    cases step : row start letter with
    | exit q =>
      constructor
      · intro h
        simp [leaveWithin,step] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨.exit step,by omega⟩
      · rintro ⟨path,_⟩
        cases path with
        | exit exactStep => rw [step] at exactStep; cases exactStep; simp [leaveWithin,step]
        | stay other _ => rw [step] at other; cases other
    | stay q =>
      constructor
      · intro h
        cases scanned : leaveWithin row letter fuel q with
        | none => simp [leaveWithin,step,scanned] at h
        | some reply =>
          obtain ⟨out,n⟩ := reply
          have replayed := (ih q out n).mp scanned
          simp [leaveWithin,step,scanned] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨.stay step replayed.1,by omega⟩
      · rintro ⟨path,h⟩
        cases path with
        | exit other => rw [step] at other; cases other
        | stay exactStep tail =>
          rw [step] at exactStep
          cases exactStep
          have replayed := (ih q port _).mpr ⟨tail,by omega⟩
          simp [leaveWithin,step,replayed]

theorem Path.exists_filling {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {shape : List (List A)} {start finish : Q} {ticks : ℕ}
    (h : Path cell shape start finish ticks) :
    ∃ w : List A, Fits shape w ∧ run cell w start = some (finish,ticks) := by
  induction h with
  | nil start => exact ⟨[], .nil, rfl⟩
  | @cons options rest letter start middle finish t₁ t₂ ok one _ ih =>
    obtain ⟨w,shape,exactRun⟩ := ih
    exact ⟨letter::w, .cons ok shape, by simp [run,one,exactRun]⟩

theorem Path.of_filling {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {shape : List (List A)} {w : List A} {start finish : Q} {ticks : ℕ}
    (fits : Fits shape w) (exactRun : run cell w start = some (finish,ticks)) :
    Path cell shape start finish ticks := by
  induction fits generalizing start finish ticks with
  | nil =>
    simp [run] at exactRun
    obtain ⟨rfl,rfl⟩ := exactRun
    exact .nil _
  | @cons options letter rest word ok _ ih =>
    cases one : cell start letter with
    | none => simp [run,one] at exactRun
    | some next =>
      obtain ⟨middle,t₁⟩ := next
      cases tail : run cell word middle with
      | none => simp [run,one,tail] at exactRun
      | some last =>
        obtain ⟨port,t₂⟩ := last
        simp [run,one,tail] at exactRun
        obtain ⟨rfl,rfl⟩ := exactRun
        exact .cons ok one (ih tail)

theorem Path.append {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {left right : List (List A)} {start middle finish : Q} {a b : ℕ}
    (h : Path cell left start middle a) (rest : Path cell right middle finish b) :
    Path cell (left ++ right) start finish (a+b) := by
  induction h with
  | nil => simpa using rest
  | cons allowed one _ ih => simpa [Nat.add_assoc] using Path.cons allowed one (ih rest)

theorem Path.split {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    (left right : List (List A)) {start finish : Q} {ticks : ℕ}
    (h : Path cell (left ++ right) start finish ticks) :
    ∃ middle a b, Path cell left start middle a ∧ Path cell right middle finish b ∧ ticks = a+b := by
  induction left generalizing start finish ticks with
  | nil => exact ⟨start,0,ticks,.nil _,h,by simp⟩
  | cons options more ih =>
    cases h with
    | cons ok one tail =>
      obtain ⟨middle,a,b,first,second,rfl⟩ := ih tail
      exact ⟨middle,_,b,.cons ok one first,second,by simp [Nat.add_assoc]⟩

theorem Maximizes.congr {P S : ℕ → Prop} {entry : Option ℕ} (h : Maximizes P entry)
    (eq : ∀ t, P t ↔ S t) : Maximizes S entry := by
  cases entry with
  | none => exact fun t ht => h t ((eq t).mpr ht)
  | some m => exact ⟨(eq m).mp h.1, fun t ht => h.2 t ((eq t).mpr ht)⟩

theorem chooseMax_sound {P S : ℕ → Prop} {left right : Option ℕ}
    (h₁ : Maximizes P left) (h₂ : Maximizes S right) :
    Maximizes (fun t => P t ∨ S t) (chooseMax left right) := by
  cases left with
  | none =>
    exact h₂.congr fun t => ⟨Or.inr, fun ht => ht.elim (fun hp => (h₁ t hp).elim) id⟩
  | some m =>
    cases right with
    | none =>
      exact h₁.congr fun t => ⟨Or.inl, fun ht => ht.elim id (fun hs => (h₂ t hs).elim)⟩
    | some n =>
      refine ⟨?_,fun t ht => ?_⟩
      · rcases le_total m n with h | h
        · rw [max_eq_right h]
          exact Or.inr h₂.1
        · rw [max_eq_left h]
          exact Or.inl h₁.1
      · rcases ht with h | h
        · exact (h₁.2 t h).trans (le_max_left _ _)
        · exact (h₂.2 t h).trans (le_max_right _ _)

theorem addCosts_sound {P S : ℕ → Prop} {left right : Option ℕ}
    (h₁ : Maximizes P left) (h₂ : Maximizes S right) :
    Maximizes (fun t => ∃ a b, P a ∧ S b ∧ t = a+b) (addCosts left right) := by
  cases left with
  | none =>
    rintro t ⟨a,b,ha,hb,_⟩
    exact h₁ a ha
  | some m =>
    cases right with
    | none =>
      rintro t ⟨a,b,ha,hb,_⟩
      exact h₂ b hb
    | some n =>
      refine ⟨⟨m,n,h₁.1,h₂.1,rfl⟩,?_⟩
      rintro _ ⟨a,b,ha,hb,rfl⟩
      exact Nat.add_le_add (h₁.2 _ ha) (h₂.2 _ hb)

theorem largest_sound {I : Type} {P : I → ℕ → Prop} {f : I → Option ℕ}
    (choices : List I) (entry : ∀ i ∈ choices, Maximizes (P i) (f i)) :
    Maximizes (fun t => ∃ i ∈ choices, P i t) (largest f choices) := by
  induction choices with
  | nil => simp [largest,Maximizes]
  | cons i more ih =>
    have first := entry i (List.mem_cons_self)
    have tail := ih fun j hj => entry j (List.mem_cons_of_mem _ hj)
    exact (chooseMax_sound first tail).congr fun _ => by
      constructor
      · rintro (first | ⟨j,hj,tail⟩)
        · exact ⟨i,List.mem_cons_self,first⟩
        · exact ⟨j,List.mem_cons_of_mem _ hj,tail⟩
      · rintro ⟨j,hj,h⟩
        rcases List.mem_cons.mp hj with rfl | tail
        · exact Or.inl h
        · exact Or.inr ⟨j,tail,h⟩

theorem identity_represents {Q A : Type} [DecidableEq Q] (cell : Q → A → Option (Q × ℕ)) :
    Represents cell [] identity := by
  intro start finish
  by_cases h : start = finish
  · subst finish
    simp only [identity, ite_true, Maximizes]
    exact ⟨.nil _,fun t path => by cases path; omega⟩
  · rw [identity, if_neg h]
    rintro t path
    cases path
    exact h rfl

theorem atom_represents {Q A : Type} [DecidableEq Q]
    (cell : Q → A → Option (Q × ℕ)) (letters : List A) :
    Represents cell [letters] (atom cell letters) := by
  intro start finish
  unfold atom
  have each (letter : A) : Maximizes (fun t => cell start letter = some (finish,t))
      (match cell start letter with
       | none => none
       | some (port,ticks) => if port = finish then some ticks else none) := by
    cases exactCell : cell start letter with
    | none => simp [Maximizes]
    | some pair =>
      obtain ⟨port,ticks⟩ := pair
      by_cases h : port = finish
      · subst finish
        simp [Maximizes]
      · simp [h,Maximizes]
  refine (largest_sound (P := fun a t => cell start a = some (finish,t)) letters
    (fun i _ => each i)).congr (fun t => ?_)
  constructor
  · rintro ⟨letter,ok,one⟩
    simpa using Path.cons ok one (Path.nil (cell := cell) finish)
  · intro path
    cases path with
    | cons ok one tail =>
      cases tail
      exact ⟨_,ok,by simpa using one⟩

theorem join_represents {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {ports : List Q} (all : ∀ q : Q, q ∈ ports) {left right : List (List A)}
    {M N : Matrix Q} (first : Represents cell left M) (second : Represents cell right N) :
    Represents cell (left ++ right) (join ports M N) := by
  intro start finish
  unfold join
  have entries (q : Q) : Maximizes
      (fun t => ∃ a b, Path cell left start q a ∧ Path cell right q finish b ∧ t = a+b)
      (addCosts (M start q) (N q finish)) :=
    addCosts_sound (first start q) (second q finish)
  refine (largest_sound ports (fun i _ => entries i)).congr (fun t => ?_)
  constructor
  · rintro ⟨middle,_,a,b,x,y,rfl⟩
    exact x.append y
  · intro together
    obtain ⟨middle,a,b,x,y,eq⟩ := Path.split left right together
    exact ⟨middle,all middle,a,b,x,y,eq⟩

theorem entry_exact_over_fillings {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {shape : List (List A)} {M : Matrix Q} (correct : Represents cell shape M)
    (start finish : Q) :
    Maximizes (fun t => ∃ w, Fits shape w ∧ run cell w start = some (finish,t))
      (M start finish) :=
  (correct start finish).congr fun _ =>
    ⟨Path.exists_filling, fun ⟨_,fits,h⟩ => Path.of_filling fits h⟩

theorem power_represents {Q A : Type} [DecidableEq Q]
    {cell : Q → A → Option (Q × ℕ)} {ports : List Q} (all : ∀ q : Q, q ∈ ports)
    {letters : List A} {matrix : Matrix Q} (single : Represents cell [letters] matrix)
    (count : ℕ) : Represents cell (List.replicate count letters) (power ports matrix count) := by
  induction count using Nat.strong_induction_on with
  | h count ih =>
    rw [power]
    by_cases zero : count = 0
    · subst count
      simpa using identity_represents cell
    · rw [if_neg zero]
      have half := ih (count/2) (by omega)
      have twice := join_represents all half half
      by_cases even : count%2 = 0
      · rw [if_pos even]
        have width : count/2 + count/2 = count := by omega
        simpa only [← List.replicate_add,width] using twice
      · rw [if_neg even]
        have width : count/2 + count/2 + 1 = count := by omega
        have final := join_represents all twice (show Represents cell (List.replicate 1 letters) matrix
          from single)
        simpa only [← List.replicate_add,width] using final

theorem run_failure_port {Q A : Type} (cell : Q → A → Option (Q × ℕ)) (w : List A) :
    run (totalize cell) w (.inr ()) = some (.inr (),0) := by
  induction w with
  | nil => rfl
  | cons a tail ih => simp [run,totalize,ih]

theorem totalized_run {Q A : Type} (cell : Q → A → Option (Q × ℕ)) (w : List A) (start : Q) :
    match run cell w start with
    | some (finish,ticks) => run (totalize cell) w (.inl start) = some (.inl finish,ticks)
    | none => ∃ spent, run (totalize cell) w (.inl start) = some (.inr (),spent) := by
  induction w generalizing start with
  | nil => rfl
  | cons a tail ih =>
    cases one : cell start a with
    | none =>
      have failed : run cell (a::tail) start = none := by simp [run,one]
      rw [failed]
      exact ⟨0,by simp [run,totalize,one,run_failure_port]⟩
    | some next =>
      obtain ⟨middle,spent⟩ := next
      have tailCorrect := ih middle
      cases remaining : run cell tail middle with
      | none =>
        rw [remaining] at tailCorrect
        obtain ⟨tailSpent,result⟩ := tailCorrect
        have failed : run cell (a::tail) start = none := by simp [run,one,remaining]
        rw [failed]
        exact ⟨spent+tailSpent,by simp [run,totalize,one,result]⟩
      | some reply =>
        obtain ⟨finish,duration⟩ := reply
        rw [remaining] at tailCorrect
        simp [run,totalize,one,remaining,tailCorrect]

theorem uniform_clock_of_no_failure {Q A : Type} {cell : Q → A → Option (Q × ℕ)}
    {shape : List (List A)} {matrix : Matrix (Q ⊕ Unit)}
    (correct : Represents (totalize cell) shape matrix) (start : Q) (budget : ℕ)
    (safe : matrix (.inl start) (.inr ()) = none)
    (bound : ∀ (finish : Q) (duration : ℕ), matrix (.inl start) (.inl finish) = some duration →
      duration ≤ budget)
    (w : List A) (fits : Fits shape w) :
    ∃ (finish : Q) (ticks : ℕ), run cell w start = some (finish,ticks) ∧ ticks ≤ budget := by
  have lifted := totalized_run cell w start
  cases concrete : run cell w start with
  | none =>
    rw [concrete] at lifted
    obtain ⟨spent,failed⟩ := lifted
    have impossible := correct (.inl start) (.inr ())
    rw [safe] at impossible
    exact (impossible spent (Path.of_filling fits failed)).elim
  | some outcome =>
    obtain ⟨finish,ticks⟩ := outcome
    rw [concrete] at lifted
    have path := Path.of_filling fits lifted
    have clock := correct (.inl start) (.inl finish)
    cases entry : matrix (.inl start) (.inl finish) with
    | none =>
      rw [entry] at clock
      exact (clock ticks path).elim
    | some maximum =>
      rw [entry] at clock
      exact ⟨finish,ticks,rfl,(clock.2 ticks path).trans (bound _ _ entry)⟩

end PvsNP.BlindSweepTimingMatrix

theorem solution {Q A : Type} [DecidableEq Q] (cell : Q → A → Option (Q × ℕ))
    (ports : List (Q ⊕ Unit)) (all : ∀ q, q ∈ ports) (letters : List A)
    (count : ℕ) (start : Q) (budget : ℕ) (w : List A)
    (fits : Fits (List.replicate count letters) w) :
    let matrix := power ports (atom (totalize cell) letters) count
    matrix (.inl start) (.inr ()) = none →
      (∀ (finish : Q) (duration : ℕ), matrix (.inl start) (.inl finish) = some duration →
        duration ≤ budget) →
      ∃ (finish : Q) (ticks : ℕ), run cell w start = some (finish,ticks) ∧ ticks ≤ budget := by
  intro matrix safe bounded
  have represented := power_represents all (atom_represents (totalize cell) letters) count
  exact uniform_clock_of_no_failure represented start budget safe bounded w fits

#print axioms solution
