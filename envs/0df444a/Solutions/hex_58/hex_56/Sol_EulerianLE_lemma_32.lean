-- Prove2me | solution 1 for EulerianLE.lemma_32
-- status  : ACCEPTED   (disprove)
-- author  : @sockpaprika
-- created : 2026-12-12T06:43:18.058263+00:00
-- url     : https://prove2.me/submissions/a1639e9b-27ea-428d-a22b-fa1ac68e6193

import Definitions.hex_a7.hex_12.Def_EulerianLE_VNode

namespace EulerianLE.StarvedOR

/-- A single self-loop. Branch zero observes the returning pulse without
consuming it, then loops forever. Branch one is the circuit initiator. -/
def net : Network where
  V := Unit
  deg := fun _ => 2
  link := fun p => ⟨(), if p.2 = 0 then 1 else 0⟩
  link_involutive := by rintro ⟨⟨⟩,i⟩; fin_cases i <;> rfl
  link_ne := by rintro ⟨⟨⟩,i⟩; fin_cases i <;> decide

abbrev v : net.V := ()
abbrev pin : net.Port := ⟨v,(0 : Fin 2)⟩
abbrev pout : net.Port := ⟨v,(1 : Fin 2)⟩

def spin : Code 2 Unit := .loop (fun _ => true) .done .done
def watch : Code 2 Unit := .waitAt 1 {0} (fun _ => spin)
def call : Code 2 Unit := .orCall .initiator 0 1 (fun _ => .done)
def prog : ∀ w, Code (net.deg w) Unit := fun _ => .par [watch,call] .done
def init : net.V → Unit := fun _ => ()
def out : ∀ w : net.V, Ctx (net.deg w) Unit → Unit := fun _ _ => ()
abbrev alg := codeProgs (G := net) (S := fun _ => Unit) (Out := fun _ => Unit) prog init out
abbrev C := Config net alg

def x : Fin 1 → VNode net := fun _ => ⟨v,some 1,(0 : Fin 2),(1 : Fin 2)⟩
def ctx : Ctx 2 Unit := ⟨(),fun _ => 0,fun _ => 0⟩
def issued : Ctx 2 Unit := {ctx with sig := Function.update ctx.sig 1 1}
def orf (line : ORLine 2) : Frame 2 Unit := .orf ⟨0,1,line⟩ (fun _ => .done)
def parallel (ct : Ctx 2 Unit) (first : List (Frame 2 Unit)) (second : Frame 2 Unit) : RunState 2 Unit :=
  ⟨ct,[.code .done],some [first,[second]]⟩

def running (s : RunState 2 Unit) : C := {Config.init alg with status := fun _ => .running s}
def sentOnce (s : RunState 2 Unit) : C := {running s with sent := Function.update (fun _ => 0) pout 1}
def flight : C := {sentOnce (parallel issued [.code watch] (orf .i4)) with transit := Function.update (fun _ => []) pin [.first]}
def queued (fst : List (Frame 2 Unit)) : C :=
  {sentOnce (parallel issued fst (orf .i4)) with
    transit := Function.update flight.transit pin []
    queue := Function.update (fun _ => []) pin [.first]}

def state : ℕ → C
  | 0 => Config.init alg
  | 1 => running (alg v).init
  | 2 => running (parallel ctx [.code watch] (.code call))
  | 3 => running (parallel ctx [.code watch] (orf .i3))
  | 4 => flight
  | 5 => queued [.code watch]
  | j+6 => if j % 2 = 0 then queued [.code spin] else queued [.code .done,.code spin]

def event : ℕ → Event net
  | 0 => .wake v
  | 4 => .deliver pin
  | _ => .op v

private theorem check (ans : Option C) (z : C) (someStep : ans.isSome = true)
    (hs : (ans.getD z).status v = z.status v)
    (ht : (ans.getD z).transit = z.transit) (hq : (ans.getD z).queue = z.queue)
    (he : (ans.getD z).sent = z.sent) (hc : (ans.getD z).consumed = z.consumed) : ans = some z := by
  cases ans with
  | none => contradiction
  | some a =>
    have eq : a.status = z.status := by funext w; cases w; exact hs
    cases a; cases z
    simp only [Option.getD_some] at ht hq he hc
    congr

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem legal (t : ℕ) : (state t).step (stdTag alg) (event t) = some (state (t+1)) := by
  have start : (state 0).Quiet := by intro w; rfl
  have deliver : flight.Quiet := by intro w; rfl
  match t with
  | 0 =>
    change (state 0).step (stdTag alg) (.wake v) = some (state 1)
    rw [Config.step,show (state 0).status v = .asleep from rfl]
    simp only [if_pos start]; apply check <;> rfl
  | 1 | 2 | 3 | 5 => apply check <;> rfl
  | 4 =>
    change flight.step (stdTag alg) (.deliver pin) = some (state 5)
    rw [Config.step,show flight.transit pin = [.first] from rfl]
    simp only [if_pos deliver]; apply check <;> rfl
  | j+6 =>
    change (state (j+6)).step (stdTag alg) (.op v) = some (state ((j+1)+6))
    by_cases h : j % 2 = 0
    · have h' : (j+1) % 2 ≠ 0 := by omega
      rw [state,state,if_pos h,if_neg h']; apply check <;> rfl
    · have h' : (j+1) % 2 = 0 := by omega
      rw [state,state,if_neg h,if_pos h']; apply check <;> rfl

def run : Run alg (stdTag alg) where
  cfg := state
  ev := fun t => some (event t)
  start := rfl
  next := legal

theorem fair : IsFair run := by
  constructor
  · intro w; exact ⟨1,by intro h; cases h⟩
  · intro t p h
    change (state t).transit p ≠ [] at h
    by_cases hp : p = pin
    · subst p
      match t with
      | 0 | 1 | 2 | 3 | 5 => exact (h rfl).elim
      | 4 => exact ⟨4,le_rfl,rfl⟩
      | j+6 => rw [state] at h; split at h <;> exact (h rfl).elim
    · exfalso; apply h
      match t with
      | 0 | 1 | 2 | 3 => rfl
      | 4 | 5 => simp [state,flight,queued,Function.update_of_ne hp]
      | j+6 => simp only [state]; split <;> simp [queued,flight]

end EulerianLE.StarvedOR

namespace EulerianLE.StarvedOR

private def stalled (s : C) : Prop :=
  (s.status v).isDone = false ∧ s.sent = flight.sent ∧ s.consumed = flight.consumed

private theorem after (t : ℕ) (h : 4 ≤ t) : stalled (state t) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h; rw [hj,Nat.add_comm]
  match j with
  | 0 | 1 => exact ⟨rfl,rfl,rfl⟩
  | k+2 =>
    change stalled (state (k+6)); rw [state]
    split <;> exact ⟨rfl,rfl,rfl⟩

private theorem stuck (t : ℕ) (h : 4 ≤ t) : run.orLineAt (x 0) t = some .i4 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h; rw [hj,Nat.add_comm]
  match j with
  | 0 | 1 => rfl
  | k+2 =>
    unfold Run.orLineAt
    rw [show run.cfg (k+2+4) = state (k+6) from rfl, state]
    by_cases even : k % 2 = 0
    · rw [if_pos even]; rfl
    · rw [if_neg even]; rfl

private theorem threadChanges : run.threadAt (x 0) 4 ≠ run.threadAt (x 0) 3 := by
  let starts : Option (List (Frame 2 Unit)) → Bool
    | some (.orf ⟨_,_,.i3⟩ _ :: _) => true
    | _ => false
  intro eq
  have bad : false = true := congrArg starts eq
  contradiction

end EulerianLE.StarvedOR

open EulerianLE EulerianLE.StarvedOR

theorem solution : ¬ (∀ {G : Network} {S Out : G.V → Type} (code : ∀ v, Code (G.deg v) (S v))
    (s₀ : ∀ v, S v) (fin : ∀ v, Ctx (G.deg v) (S v) → Out v) (tag : Tag (codeProgs code s₀ fin))
    (ρ : Run (codeProgs code s₀ fin) tag) (hρ : IsFair ρ)
    (k : ℕ) (x : Fin (k + 1) → VNode G) (b : Fin (k + 1) → Bool)
    (hcirc : ∀ h, G.link (x h).outPort = (x (h + 1)).inPort)
    (hports : Function.Injective fun hb : Fin (k + 1) × Bool =>
      if hb.2 then (x hb.1).inPort else (x hb.1).outPort)
    (hloc : ∀ h h', (x h).v = (x h').v → (x h).loc = (x h').loc → h = h')
    (t₀ : ℕ) (hstart : ρ.orLineAt (x 0) t₀ = some .i3)
    (h_i : ∀ h, ∀ p ∈ [(x h).inPort, (x h).outPort],
      (ρ.cfg t₀).queue p = [] ∧ (ρ.cfg t₀).transit p = [])
    (h_ii : ∀ t, t₀ ≤ t →
      (∀ t', t₀ ≤ t' → t' ≤ t → ∀ o, ρ.orLineAt (x 0) t' ≠ some (.ret o)) →
      (∀ h, ∀ p ∈ [(x h).inPort, (x h).outPort],
          ((ρ.cfg (t + 1)).sent p ≠ (ρ.cfg t).sent p ∨
            (ρ.cfg (t + 1)).consumed p ≠ (ρ.cfg t).consumed p) →
          (ρ.orLineAt (x h) t).isSome ∧ ρ.threadAt (x h) (t + 1) ≠ ρ.threadAt (x h) t) ∧
      (∀ h, ρ.CompletesAt (x h).v t →
          ∃ t', t₀ ≤ t' ∧ t' ≤ t ∧ ∃ o, ρ.orLineAt (x h) t' = some (.ret o)))
    (h_iii : ∀ h, h ≠ 0 →
      ρ.orLineAt (x h) t₀ = some (.p3 (b h)) ∨
      ((∀ t', t' ≤ t₀ → ρ.orLineAt (x h) t' = none) ∧
        ∀ t, t₀ ≤ t → (∀ t', t' ≤ t → ρ.orLineAt (x h) t' = none) →
          (∃ s, (ρ.cfg t).status (x h).v = .running s) →
          ((ρ.cfg t).queue (x h).inPort ≠ [] ∨ (ρ.cfg t).queue (x h).outPort ≠ []) →
          ∃ t₁, t ≤ t₁ ∧ (∀ t', t ≤ t' → t' < t₁ → ∃ w, ρ.ev t' = some (.op w)) ∧
            ρ.orLineAt (x h) t₁ = some (.p3 (b h)))),
    ∃ τ : Fin (k + 1) → ℕ,
      (∀ h, t₀ ≤ τ h ∧ ρ.orLineAt (x h) (τ h) = some (.ret (orExpected b h)) ∧
        (∀ t o, t₀ ≤ t → t < τ h → ρ.orLineAt (x h) t ≠ some (.ret o)) ∧
        ∀ p ∈ [(x h).inPort, (x h).outPort],
          (ρ.cfg (τ h)).consumed p + (ρ.cfg t₀).sent (G.link p) =
            (ρ.cfg t₀).consumed p + (ρ.cfg (τ 0)).sent (G.link p)) ∧
      ∀ h, h ≠ 0 → τ h < τ 0) := by
  intro claim
  letI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have circ (i : Fin 1) : net.link (x i).outPort = (x (i+1)).inPort := rfl
  have distinct : Function.Injective (fun hb : Fin 1 × Bool => if hb.2 then (x hb.1).inPort else (x hb.1).outPort) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq; have e : i=j := Subsingleton.elim _ _; subst j
    cases a <;> cases b <;> first | rfl | (exfalso; exact (by decide : pin ≠ pout) eq) | (exfalso; exact (by decide : pout ≠ pin) eq)
  have res := @claim net (fun _ => Unit) (fun _ => Unit) prog init out (stdTag alg) run fair 0 x (fun _ => false)
    circ distinct (fun _ _ _ _ => Subsingleton.elim _ _) 3 rfl (fun _ _ _ => ⟨rfl,rfl⟩)
  have bad : ∀ t, 3 ≤ t → ∀ o, run.orLineAt (x 0) t ≠ some (.ret o) := by
    intro t ht o
    by_cases atStart : t=3
    · subst t; change some (ORLine.i3 (deg := 2)) ≠ some (.ret o); simp
    · have line : run.orLineAt (x 0) t = some .i4 := stuck t (by omega)
      rw [line]; simp
  have witness := res (by
    intro t ht _
    constructor
    · intro i p _ diff
      have hi : i = 0 := Subsingleton.elim _ _; subst i
      by_cases start : t = 3
      · subst t; exact ⟨rfl,threadChanges⟩
      · obtain ⟨_,s,c⟩ := after t (by omega)
        obtain ⟨_,s',c'⟩ := after (t+1) (by omega)
        change (state (t+1)).sent p ≠ (state t).sent p ∨ (state (t+1)).consumed p ≠ (state t).consumed p at diff
        simp [s,c,s',c'] at diff
    · intro i finished
      have hf : ((state (t+1)).status v).isDone = true := finished.2
      have no := (after (t+1) (by omega)).1
      exact (Bool.false_ne_true (no.symm.trans hf)).elim)
    (fun i ne => (ne (Subsingleton.elim i 0)).elim)
  obtain ⟨τ,hτ,_⟩ := witness
  exact bad (τ 0) (hτ 0).1 _ (hτ 0).2.1
