-- Prove2me | solution 1 for BinaryTM2.run_with_unary_timeout
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:02:17.253052+00:00
-- url     : https://prove2.me/submissions/6c831ead-026b-4ab0-9250-ef3978250cd7

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

/-! The stack-transfer induction follows the public proof of IntConeFPT.oracle_substitution
(submission 74be09e8-3417-4cfa-9e0c-ea7789b15925). The fuel simulation and the
clean halt, including timeout on a machine with nonempty work stacks, are proved below. -/

open Turing Function HMBinPacking

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

namespace BinaryClock
noncomputable section

private inductive Aux | io | fuel | tmp deriving DecidableEq
private instance : Fintype Aux := Fintype.ofList [.io,.fuel,.tmp] (by intro j; cases j <;> simp)
private inductive Phase | read | flipIn | writeIn | flipOut | writeOut | clean deriving DecidableEq
private instance : Fintype Phase := Fintype.ofList [.read,.flipIn,.writeIn,.flipOut,.writeOut,.clean]
  (by intro j; cases j <;> simp)

variable (P : TM2ComputableAux Bool Bool)

private abbrev K := P.tm.K ⊕ Aux
private abbrev Γ : K P → Type
  | .inl k => P.tm.Γ k
  | .inr _ => Bool
private abbrev Λ := Option P.tm.Λ ⊕ Phase
private abbrev State := P.tm.σ × Option Bool
private abbrev Code := TM2.Stmt (Γ P) (Λ P) (State P)
private abbrev Cfg := TM2.Cfg (Γ P) (Λ P) (State P)

private def pack (s : ∀ k,List (P.tm.Γ k)) (x f v : List Bool) : ∀ k, List (Γ P k)
  | .inl k => s k
  | .inr .io => x
  | .inr .fuel => f
  | .inr .tmp => v

private abbrev idle : ∀ k,List (P.tm.Γ k) := fun _ => []

private theorem updP (s : ∀ k,List (P.tm.Γ k)) (x f v : List Bool) (k : P.tm.K) (w : List (P.tm.Γ k)) :
    update (pack P s x f v) (.inl k) w = pack P (update s k w) x f v := by
  funext i
  rcases i with i|i
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack,update,h]
  · cases i <;> rfl

private theorem updIO (s : ∀ k,List (P.tm.Γ k)) (x f v w : List Bool) :
    update (pack P s x f v) (.inr .io) w = pack P s w f v := by
  funext i; rcases i with i|i; rfl; cases i <;> rfl
private theorem updFuel (s : ∀ k,List (P.tm.Γ k)) (x f v w : List Bool) :
    update (pack P s x f v) (.inr .fuel) w = pack P s x w v := by
  funext i; rcases i with i|i; rfl; cases i <;> rfl
private theorem updTmp (s : ∀ k,List (P.tm.Γ k)) (x f v w : List Bool) :
    update (pack P s x f v) (.inr .tmp) w = pack P s x f w := by
  funext i; rcases i with i|i; rfl; cases i <;> rfl

private def lift : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ → Code P
  | .push k g a => .push (.inl k) (fun s => g s.1) (lift a)
  | .peek k g a => .peek (.inl k) (fun s o => (g s.1 o,none)) (lift a)
  | .pop k g a => .pop (.inl k) (fun s o => (g s.1 o,none)) (lift a)
  | .load g a => .load (fun s => (g s.1,none)) (lift a)
  | .branch g a b => .branch (fun s => g s.1) (lift a) (lift b)
  | .goto g => .goto (fun s => .inl (some (g s.1)))
  | .halt => .goto (fun _ => .inl none)

private def phaseCfg (l : Λ P) (a : P.tm.σ) (s : ∀ k,List (P.tm.Γ k)) (x f v : List Bool) :
    Cfg P := ⟨some l,(a,none),pack P s x f v⟩

private def simCfg (c : P.tm.Cfg) (f : List Bool) : Cfg P :=
  phaseCfg P (.inl c.l) c.var c.stk [] f []

private theorem lift_correct (p : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ) (v : P.tm.σ)
    (s : ∀ k, List (P.tm.Γ k)) (f : List Bool) :
    TM2.stepAux (lift P p) (v,none) (pack P s [] f []) = simCfg P (TM2.stepAux p v s) f := by
  induction p generalizing v s with
  | push k g a ih => simpa only [lift,TM2.stepAux,updP,pack] using ih v (update s k (g v :: s k))
  | peek k g a ih => exact ih _ _
  | pop k g a ih =>
    simpa only [lift,TM2.stepAux,updP,pack] using ih (g v (s k).head?) (update s k (s k).tail)
  | load g a ih => exact ih _ _
  | branch g a b ia ib => cases e : g v <;> simp [lift,TM2.stepAux,e,ia,ib]
  | goto => rfl
  | halt => rfl

private def mv (a b : K P) (read : Γ P a → Bool) (write : Bool → Γ P b)
    (here target : Λ P) : Code P :=
  .pop a (fun s o => (s.1,o.map read)) (.branch (fun s => s.2.isSome)
    (.push b (fun s => write (s.2.getD false)) (.load (fun s => (s.1,none)) (.goto fun _ => here)))
    (.load (fun s => (s.1,none)) (.goto fun _ => target)))

private def wipe : List P.tm.K → Code P
  | [] => .load (fun _ => (P.tm.initialState,none)) .halt
  | k::ks => .pop (.inl k) (fun s o => (s.1,if o.isSome then some true else none))
      (.branch (fun s => s.2.isSome) (.load (fun s => (s.1,none)) (.goto fun _ => .inr .clean))
        (wipe ks))

private def prog : Λ P → Code P
  | .inl l => .pop (.inr .fuel) (fun s o => (s.1,o))
      (.branch (fun s => s.2.isSome)
        (.load (fun s => (s.1,none)) (match l with
          | some l => lift P (P.tm.m l)
          | none => .goto (fun _ => .inl none)))
        (.load (fun s => (s.1,none)) (.goto fun _ => .inr .flipOut)))
  | .inr .read => .pop (.inr .io) (fun s o => (s.1,o))
      (.branch (fun s => s.2.getD false)
        (.push (.inr .fuel) (fun _ => true) (.load (fun s => (s.1,none)) (.goto fun _ => .inr .read)))
        (.load (fun s => (s.1,none)) (.goto fun _ => .inr .flipIn)))
  | .inr .flipIn => mv P (.inr .io) (.inr .tmp) id id (.inr .flipIn) (.inr .writeIn)
  | .inr .writeIn => mv P (.inr .tmp) (.inl P.tm.k₀) id P.inputAlphabet.symm
      (.inr .writeIn) (.inl (some P.tm.main))
  | .inr .flipOut => mv P (.inl P.tm.k₁) (.inr .tmp) P.outputAlphabet id (.inr .flipOut) (.inr .writeOut)
  | .inr .writeOut => mv P (.inr .tmp) (.inr .io) id id (.inr .writeOut) (.inr .clean)
  | .inr .clean => wipe P Finset.univ.toList

private def clockMachine : TM2ComputableAux Bool Bool where
  tm := { K := K P, Γ := Γ P, k₀ := .inr .io, k₁ := .inr .io, Λ := Λ P, main := .inr .read,
          σ := State P, initialState := (P.tm.initialState,none), m := prog P }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def Reach (n : ℕ) (x y : Cfg P) : Prop :=
  ∃ k ≤ n, (flip Option.bind (TM2.step (prog P)))^[k] (some x) = some y

private theorem one {x y : Cfg P} (h : TM2.step (prog P) x = some y) : Reach P 1 x y :=
  ⟨1,le_rfl,h⟩

private theorem join {a b : ℕ} {x y z : Cfg P} (h : Reach P a x y) (g : Reach P b y z) :
    Reach P (a+b) x z := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  exact ⟨v+u,by omega,by rw [Function.iterate_add_apply,he,hf]⟩

private theorem widen {a b : ℕ} {x y : Cfg P} (h : Reach P a x y) (hab : a ≤ b) : Reach P b x y := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu.trans hab,he⟩

private theorem iterHead (n : ℕ) (x : List Bool) (fuel : List Bool) :
    Reach P (n+1)
      (phaseCfg P (.inr .read) P.tm.initialState (idle P) (List.replicate n true ++ false::x) fuel [])
      (phaseCfg P (.inr .flipIn) P.tm.initialState (idle P) x (List.replicate n true ++ fuel) []) := by
  induction n generalizing fuel with
  | zero =>
    apply one
    simp [phaseCfg,TM2.step,prog,TM2.stepAux,updIO,pack]
  | succ n ih =>
    have h := ih (true::fuel)
    have hs : Reach P 1
        (phaseCfg P (.inr .read) P.tm.initialState (idle P) (true::(List.replicate n true ++ false::x)) fuel [])
        (phaseCfg P (.inr .read) P.tm.initialState (idle P) (List.replicate n true ++ false::x) (true::fuel) []) := by
      apply one
      simp [phaseCfg,TM2.step,prog,TM2.stepAux,updIO,updFuel,pack]
    have h' := join P hs h
    have hl : List.replicate n true ++ true::fuel = List.replicate (n+1) true ++ fuel := by
      rw [List.replicate_succ']; simp
    rw [hl] at h'
    simpa [List.replicate_succ,Nat.add_comm,Nat.add_assoc] using h'

private def totalStep (c : P.tm.Cfg) : P.tm.Cfg := (P.tm.step c).getD c

private theorem simStep (c : P.tm.Cfg) (f : List Bool) :
    TM2.step (prog P) (simCfg P c (true::f)) = some (simCfg P (totalStep P c) f) := by
  rcases c with ⟨l,v,s⟩
  cases l with
  | none => simp [simCfg,totalStep,phaseCfg,TM2.step,prog,TM2.stepAux,updFuel,pack] <;> exact ⟨rfl,rfl,rfl⟩
  | some l =>
    simp only [simCfg,phaseCfg,TM2.step,prog,TM2.stepAux,pack,Option.isSome_some,List.head?_cons,
      Option.getD_some,List.tail_cons,updFuel,cond_true,totalStep,FinTM2.step]
    exact congrArg some (lift_correct P _ _ _ _)

private theorem simulate (n : ℕ) (c : P.tm.Cfg) :
    Reach P (n+1) (simCfg P c (List.replicate n true))
      (phaseCfg P (.inr .flipOut) ((totalStep P)^[n] c).var ((totalStep P)^[n] c).stk [] [] []) := by
  induction n generalizing c with
  | zero =>
    apply one
    rcases c with ⟨l,v,s⟩
    cases l <;> simp [simCfg,phaseCfg,prog,TM2.step,TM2.stepAux,updFuel,pack] <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,Function.iterate_succ_apply]
    exact widen P (join P (one P (simStep P c _)) (ih (totalStep P c))) (by omega)


private theorem moveRun {a b : K P} (hab : a ≠ b) (f : Γ P a → Bool) (g : Bool → Γ P b)
    (here target : Λ P) (hm : prog P here = mv P a b f g here target) (u : P.tm.σ) :
    ∀ (xs : List (Γ P a)) (S : ∀ k, List (Γ P k)), S a = xs →
      Reach P (xs.length + 1) ⟨some here, (u,none), S⟩
        ⟨some target,(u,none),update (update S a []) b ((xs.map (g ∘ f)).reverse ++ S b)⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    apply one
    simp [TM2.step,hm,mv,TM2.stepAux,hS,update_of_ne hab.symm]
  | cons x xs ih =>
    intro S hS
    let S' := update (update S a xs) b (g (f x) :: S b)
    have h1 : TM2.step (prog P) ⟨some here,(u,none),S⟩ = some ⟨some here,(u,none),S'⟩ := by
      simp [TM2.step,hm,mv,TM2.stepAux,hS,S',update_of_ne hab.symm]
    have h2 := ih S' (by simp [S',update_of_ne hab])
    have eqs : update (update S' a []) b ((xs.map (g ∘ f)).reverse ++ S' b) =
        update (update S a []) b (((x :: xs).map (g ∘ f)).reverse ++ S b) := by
      funext k
      by_cases hb : k = b
      · subst hb; simp [S']
      · by_cases ha : k = a
        · subst ha; simp [S',update_of_ne hab]
        · simp [S',update_of_ne ha,update_of_ne hb]
    rw [eqs] at h2
    exact widen P (join P (one P h1) h2) (by simp; omega)

private theorem initStacks (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k; by_cases h : k = tm.k₀
  · subst k; simp [initList]
  · simp [h,initList,update]

private theorem haltStacks (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = update (fun _ => []) tm.k₁ s := by
  funext k; by_cases h : k = tm.k₁
  · subst k; simp [haltList]
  · simp [h,haltList,update]

private theorem readInput (x fuel : List Bool) :
    Reach P (2*(x.length+1)) (phaseCfg P (.inr .flipIn) P.tm.initialState (idle P) x fuel [])
      (simCfg P (initList P.tm (x.map P.inputAlphabet.symm)) fuel) := by
  have h₁ := moveRun P (a := .inr .io) (b := .inr .tmp) (by intro h; cases h) id id
    (.inr .flipIn) (.inr .writeIn) rfl P.tm.initialState x (pack P (idle P) x fuel []) rfl
  simp only [updIO,updTmp,pack,id_comp,List.map_id,List.append_nil] at h₁
  have h₂ := moveRun P (a := .inr .tmp) (b := .inl P.tm.k₀) (by simp) id P.inputAlphabet.symm
    (.inr .writeIn) (.inl (some P.tm.main)) rfl P.tm.initialState x.reverse
    (pack P (idle P) [] fuel x.reverse) rfl
  simp only [updTmp,updP,pack,comp_id,List.map_reverse,List.reverse_reverse,List.length_reverse,
    idle,List.append_nil] at h₂
  have h := join P h₁ h₂
  change Reach P _ _ (phaseCfg P (.inl (some P.tm.main)) P.tm.initialState
    (initList P.tm (x.map P.inputAlphabet.symm)).stk [] fuel [])
  rw [initStacks]
  exact widen P h (by omega)

private def wordOf (c : P.tm.Cfg) : List Bool := (c.stk P.tm.k₁).map P.outputAlphabet

private theorem takeOutput (c : P.tm.Cfg) :
    Reach P (2*((wordOf P c).length+1)) (phaseCfg P (.inr .flipOut) c.var c.stk [] [] [])
      (phaseCfg P (.inr .clean) c.var (update c.stk P.tm.k₁ []) (wordOf P c) [] []) := by
  have h₁ := moveRun P (a := .inl P.tm.k₁) (b := .inr .tmp) (by simp) P.outputAlphabet id
    (.inr .flipOut) (.inr .writeOut) rfl c.var (c.stk P.tm.k₁) (pack P c.stk [] [] []) rfl
  simp only [updP,updTmp,pack,id_comp,List.append_nil] at h₁
  have h₂ := moveRun P (a := .inr .tmp) (b := .inr .io) (by intro h; cases h) id id
    (.inr .writeOut) (.inr .clean) rfl c.var (wordOf P c).reverse
    (pack P (update c.stk P.tm.k₁ []) [] [] (wordOf P c).reverse) rfl
  simp only [updTmp,updIO,pack,id_comp,List.map_id,List.reverse_reverse,List.length_reverse,List.append_nil] at h₂
  exact widen P (join P h₁ h₂) (by simp [wordOf]; omega)

private def mass (s : ∀ k,List (P.tm.Γ k)) := ∑ k,(s k).length

private theorem massUpdate (s : ∀ k,List (P.tm.Γ k)) (i : P.tm.K) (z : List (P.tm.Γ i)) :
    mass P (update s i z) + (s i).length = mass P s + z.length := by
  classical
  unfold mass
  rw [← Finset.add_sum_erase Finset.univ (fun k => ((update s i z) k).length) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k => (s k).length) (Finset.mem_univ i)]
  have same : (∑ k ∈ Finset.univ.erase i, ((update s i z) k).length) =
      ∑ k ∈ Finset.univ.erase i,(s k).length := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [same,update_self]
  omega

private def first (s : ∀ k,List (P.tm.Γ k)) : List P.tm.K → Option P.tm.K
  | [] => none
  | k::ks => if (s k).isEmpty then first s ks else some k

private theorem firstSome (s : ∀ k,List (P.tm.Γ k)) (ks : List P.tm.K) (i : P.tm.K)
    (h : first P s ks = some i) : s i ≠ [] := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    cases hk : s k with
    | nil => exact ih (by simpa [first,hk] using h)
    | cons b bs =>
      have hi : k = i := by simpa [first,hk] using h
      subst i; rw [hk]; simp

private theorem firstNone (s : ∀ k,List (P.tm.Γ k)) (ks : List P.tm.K)
    (h : first P s ks = none) : ∀ i ∈ ks, s i = [] := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    cases hk : s k with
    | nil =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hk
      · exact ih (by simpa [first,hk] using h) i hi
    | cons b bs => simp [first,hk] at h

private theorem wipeEval (ks : List P.tm.K) (v : P.tm.σ) (s : ∀ k,List (P.tm.Γ k)) (y : List Bool) :
    TM2.stepAux (wipe P ks) (v,none) (pack P s y [] []) =
      match first P s ks with
      | none => ⟨none,(P.tm.initialState,none),pack P s y [] []⟩
      | some k => phaseCfg P (.inr .clean) v (update s k (s k).tail) y [] [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases hk : s k with
    | nil =>
      have hz : update s k [] = s := by rw [← hk,Function.update_eq_self]
      simpa only [wipe,TM2.stepAux,pack,hk,List.head?_nil,List.tail_nil,Option.isSome_none,
        Bool.false_eq_true,if_false,cond_false,updP,hz,first,List.isEmpty_nil,if_true] using ih
    | cons b bs =>
      simp [wipe,TM2.stepAux,pack,hk,first,phaseCfg,updP]

private theorem clearAll (v : P.tm.σ) (s : ∀ k,List (P.tm.Γ k)) (y : List Bool) :
    Reach P (mass P s + 1) (phaseCfg P (.inr .clean) v s y [] [])
      ⟨none,(P.tm.initialState,none),pack P (idle P) y [] []⟩ := by
  classical
  generalize hn : mass P s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    let ks : List P.tm.K := Finset.univ.toList
    cases hpick : first P s ks with
    | none =>
      have hs : s = idle P := by
        funext i
        exact firstNone P s ks hpick i (by simp [ks])
      have hstep := wipeEval P ks v s y
      rw [hpick] at hstep
      apply widen P (one P (y := ⟨none,(P.tm.initialState,none),pack P (idle P) y [] []⟩) ?_) (by omega)
      change some (TM2.stepAux (wipe P ks) _ _) = _
      rw [hstep,hs]
    | some k =>
      have hne := firstSome P s ks k hpick
      let s' := update s k (s k).tail
      have hl : 0 < (s k).length := List.length_pos_iff.mpr hne
      have hm : mass P s' + 1 = n := by
        have h := massUpdate P s k (s k).tail
        simp only [List.length_tail] at h
        dsimp only [s']; omega
      have hstep := wipeEval P ks v s y
      rw [hpick] at hstep
      have hr : Reach P 1 (phaseCfg P (.inr .clean) v s y [] [])
            (phaseCfg P (.inr .clean) v s' y [] []) := one P (congrArg some hstep)
      exact widen P (join P hr (ih (mass P s') (by omega) s' rfl)) (by omega)



private def depth {K' Λ' σ : Type} {Γ' : K' → Type} : TM2.Stmt Γ' Λ' σ → ℕ
  | .push _ _ q => depth q + 1
  | .pop _ _ q => depth q
  | .peek _ _ q => depth q
  | .load _ q => depth q
  | .branch _ q r => max (depth q) (depth r)
  | .goto _ | .halt => 0

private theorem stackBound {K' Λ' σ : Type} [DecidableEq K'] {Γ' : K' → Type}
    (p : TM2.Stmt Γ' Λ' σ) (v : σ) (s : ∀ i, List (Γ' i)) (i : K') :
    ((TM2.stepAux p v s).stk i).length ≤ (s i).length + depth p := by
  induction p generalizing v s with
  | push k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i; simp <;> omega
    · simp [Function.update_of_ne h] <;> omega
  | pop k f p ih =>
    simp only [TM2.stepAux,depth]; refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i; simp <;> omega
    · simp [Function.update_of_ne h]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q hp hq =>
    cases h : f v
    · simpa only [TM2.stepAux,h,cond_false,depth] using
        (hq v s).trans (Nat.add_le_add_left (le_max_right (depth p) (depth q)) _)
    · simpa only [TM2.stepAux,h,cond_true,depth] using
        (hp v s).trans (Nat.add_le_add_left (le_max_left (depth p) (depth q)) _)
  | goto => simp [TM2.stepAux,depth]
  | halt => simp [TM2.stepAux,depth]

private def growth : ℕ := ∑ l,depth (P.tm.m l)

private def initial (x : List Bool) := initList P.tm (x.map P.inputAlphabet.symm)
private def lastState (n : ℕ) (x : List Bool) := (totalStep P)^[n] (initial P x)
private def answer (n : ℕ) (x : List Bool) := wordOf P (lastState P n x)

private theorem limitedLength (n : ℕ) (x : List Bool) (k : P.tm.K) :
    ((lastState P n x).stk k).length ≤ x.length+n*growth P := by
  induction n with
  | zero =>
    change ((initList P.tm (x.map P.inputAlphabet.symm)).stk k).length ≤ _
    rw [initStacks]
    by_cases hk : k = P.tm.k₀
    · subst k; simp
    · simp [Function.update_of_ne hk]
  | succ n ih =>
    change (((totalStep P)^[n+1] (initial P x)).stk k).length ≤ _
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    change ((totalStep P (lastState P n x)).stk k).length ≤ _
    generalize hc : lastState P n x = c at ih ⊢
    obtain ⟨l,v,s⟩ := c
    cases l with
    | none =>
      change (s k).length ≤ _ at ih ⊢; omega
    | some l =>
      have hdep : depth (P.tm.m l) ≤ growth P :=
        Finset.single_le_sum (f := fun l => depth (P.tm.m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hstep := stackBound (P.tm.m l) v s k
      change ((TM2.stepAux (P.tm.m l) v s).stk k).length ≤ _
      change (s k).length ≤ _ at ih
      omega

private theorem agree (n : ℕ) (c d : P.tm.Cfg)
    (h : (flip bind P.tm.step)^[n] (some c) = some d) : (totalStep P)^[n] c = d := by
  induction n generalizing d with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hp : (flip bind P.tm.step)^[n] (some c) with
    | none => rw [hp] at h; contradiction
    | some b =>
      rw [hp] at h
      change P.tm.step b = some d at h
      rw [ih b hp]
      change (P.tm.step b).getD b = d
      rw [h]; rfl

private theorem agreesOnTime {n : ℕ} {x y : List Bool} (h : OutputsWithin P x y n) : answer P n x = y := by
  obtain ⟨h⟩ := h
  let d := haltList P.tm (y.map P.outputAlphabet.symm)
  have hit : (totalStep P)^[h.steps] (initial P x) = d := agree P h.steps _ _ h.evals_in_steps
  have fixed (j : ℕ) : (totalStep P)^[j] d = d := by
    induction j with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply',ih]; rfl
  change wordOf P ((totalStep P)^[n] (initial P x)) = y
  rw [show n = (n-h.steps)+h.steps from (Nat.sub_add_cancel h.steps_le_m).symm,
    Function.iterate_add_apply,hit,fixed]
  change ((haltList P.tm (y.map P.outputAlphabet.symm)).stk P.tm.k₁).map P.outputAlphabet = y
  rw [haltStacks,Function.update_self]; simp

private theorem clockBound (n : ℕ) (x : List Bool) :
    OutputsWithin (clockMachine P) (List.replicate n true ++ false::x) (answer P n x)
      ((10 + (Fintype.card P.tm.K+2)*(growth P+1))*(n+x.length+1)) := by
  let d := lastState P n x
  let out := wordOf P d
  let u := List.replicate n true ++ false::x
  let fuel := List.replicate n true
  have hi : initList (clockMachine P).tm (u.map (clockMachine P).inputAlphabet.symm) =
      phaseCfg P (.inr .read) P.tm.initialState (idle P) u [] [] := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,(initStacks (clockMachine P).tm _).trans ?_⟩
    funext k
    rcases k with k|a
    · rfl
    · cases a with
      | io => exact List.map_id u
      | fuel => rfl
      | tmp => rfl
  have hf : (⟨none,(P.tm.initialState,none),pack P (idle P) out [] []⟩ : Cfg P) =
      haltList (clockMachine P).tm (out.map (clockMachine P).outputAlphabet.symm) := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,Eq.trans ?_ (haltStacks (clockMachine P).tm _).symm⟩
    funext k
    rcases k with k|a
    · rfl
    · cases a with
      | io => exact (List.map_id out).symm
      | fuel => rfl
      | tmp => rfl
  have h₁ := iterHead P n x []
  simp only [List.append_nil] at h₁
  have h₂ := readInput P x fuel
  have h₃ := simulate P n (initial P x)
  have h₄ := takeOutput P d
  have h₅ := clearAll P d.var (update d.stk P.tm.k₁ []) out
  have h := join P (join P (join P (join P h₁ h₂) h₃) h₄) h₅
  change Reach P _ (phaseCfg P (.inr .read) _ _ u [] [])
      ⟨none,(P.tm.initialState,none),pack P (idle P) out [] []⟩ at h
  rw [← hi,hf] at h
  obtain ⟨j,hj,hit⟩ := h
  refine ⟨⟨⟨j,hit⟩,hj.trans ?_⟩⟩
  have hlim (k : P.tm.K) : (d.stk k).length ≤ x.length+n*growth P := limitedLength P n x k
  have ho : out.length ≤ x.length+n*growth P := by simpa [out,wordOf] using hlim P.tm.k₁
  have hm : mass P d.stk ≤ Fintype.card P.tm.K*(x.length+n*growth P) := by
    calc
      _ ≤ ∑ _k : P.tm.K, (x.length+n*growth P) := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hlim k)
      _ = _ := by simp
  have hu : mass P (update d.stk P.tm.k₁ []) ≤ mass P d.stk := by
    have ha := massUpdate P d.stk P.tm.k₁ []
    simp only [List.length_nil,Nat.add_zero] at ha; omega
  let V := n+x.length+1
  have hv : x.length + n*growth P ≤ (growth P+1)*V := by
    dsimp [V]; nlinarith [Nat.zero_le (x.length * growth P)]
  have hmo := hu.trans (hm.trans (Nat.mul_le_mul_left _ hv))
  have hoo := ho.trans hv
  change n+1+2*(x.length+1)+(n+1)+2*(out.length+1)+
    (mass P (update d.stk P.tm.k₁ [])+1) ≤ _
  calc
    _ ≤ (n+1+2*(x.length+1)+(n+1)+2) + 2*((growth P+1)*V) +
        (Fintype.card P.tm.K*((growth P+1)*V)+1) := by omega
    _ ≤ 10*V + (Fintype.card P.tm.K+2)*((growth P+1)*V) := by
      dsimp only [V]; ring_nf; omega
    _ = _ := by dsimp only [V]; ring

end
end BinaryClock

theorem solution (P : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ) (out : ℕ → List Bool → List Bool),
      (∀ (n : ℕ) (x y : List Bool), OutputsWithin P x y n → out n x = y) ∧
      ∀ (n : ℕ) (x : List Bool),
        OutputsWithin M (List.replicate n true ++ false :: x) (out n x) (a * (n+x.length+1)) := by
  exact ⟨BinaryClock.clockMachine P,_,BinaryClock.answer P,fun _ _ _ h => BinaryClock.agreesOnTime P h,
    BinaryClock.clockBound P⟩
