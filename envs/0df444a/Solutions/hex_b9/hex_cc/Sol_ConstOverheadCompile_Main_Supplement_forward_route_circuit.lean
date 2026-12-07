-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.forward_route_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:46:04.238671+00:00
-- url     : https://prove2.me/submissions/4156e5ca-7ffa-48a4-b71f-02f29e606bc0

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
inductive Formula (k : Nat) where
  | var : Fin k → Formula k
  | lit : Bool → Formula k
  | neg : Formula k → Formula k
  | and : Formula k → Formula k → Formula k
  | or : Formula k → Formula k → Formula k

namespace Formula
def cost {k : Nat} : Formula k → Nat
  | var _ => 0
  | lit _ => 1
  | neg a => a.cost+1
  | and a b => a.cost+b.cost+1
  | or a b => a.cost+b.cost+1

def eval {k : Nat} (x : Bits k) : Formula k → Bool
  | var j => x j
  | lit b => b
  | neg a => !(eval x a)
  | and a b => eval x a && eval x b
  | or a b => eval x a || eval x b
end Formula
variable {n : Nat}

def values {m : Nat} (c : Circuit n m) (x : Bits n) : List Bool :=
  c.gates.foldl (fun a g => a ++ [g.value a]) (List.ofFn x)

theorem len_fold (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun a g => a ++ [g.value a]) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

theorem values_length {m : Nat} (c : Circuit n m) (x : Bits n) :
    (values c x).length = n + c.gates.length := by
  simp [values, len_fold]

def blank {m : Nat} (c : Circuit n m) : Circuit n 0 where
  gates := c.gates
  valid := c.valid
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

def push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) : Circuit n 0 where
  gates := c.gates ++ [g]
  valid := by
    intro i z hz j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hz
      exact c.valid i z hz j hj
    · have hi' : i = c.gates.length := by
        obtain ⟨he, _⟩ := List.getElem?_eq_some_iff.mp hz
        simp at he
        omega
      subst i
      simp at hz
      subst z
      exact hg j hj
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

theorem values_push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    values (push c g hg) x = values c x ++ [g.value (values c x)] := by
  simp [values, push, List.foldl_append]

theorem push_old (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n)
    (i : Nat) (hi : i < n + c.gates.length) :
    (values (push c g hg) x).getD i false = (values c x).getD i false := by
  rw [values_push]
  have h : i < (values c x).length := by rw [values_length]; exact hi
  simp [List.getD, List.getElem?_append_left h]

theorem push_new (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    (values (push c g hg) x).getD (n + c.gates.length) false = g.value (values c x) := by
  rw [values_push, ← values_length c x]
  simp [List.getD]

theorem push_len (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) :
    (push c g hg).gates.length = c.gates.length + 1 := by
  simp [push]



theorem extend_formula {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (f : Formula k) :
    ∃ (d : Circuit n 0) (out : Nat), out < n+d.gates.length ∧
      d.gates.length = c.gates.length+f.cost ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, (values d x).getD out false =
        f.eval (fun j => (values c x).getD (w j) false) := by
  induction f generalizing c with
  | var j =>
    exact ⟨c,w j,hw j,by simp [Formula.cost],fun _ _ _ => rfl,fun _ => rfl⟩
  | lit b =>
    let d := push c (.const b) (by simp [Gate.refs])
    have hd : d.gates.length = c.gates.length+1 := push_len _ _ _
    exact ⟨d,n+c.gates.length,by omega,hd,
      fun x j hj => push_old _ _ _ x j hj,fun x => push_new _ _ _ x⟩
  | neg a ih =>
    obtain ⟨d,b,hb,hd,hold,heval⟩ := ih c hw
    let e := push d (.neg b) (by simp [Gate.refs]; exact hb)
    have hlen : e.gates.length = d.gates.length+1 := push_len _ _ _
    refine ⟨e,n+d.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old d (.neg b) _ x j (by omega),hold x j hj]
    · intro x
      rw [push_new d (.neg b) _ x]
      change (!(values d x).getD b false) = (!(a.eval _))
      rw [heval]
  | and a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.conj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.conj wa wb) _ x j (by omega), old2 x j (by omega),old1 x j hj]
    · intro x
      rw [push_new c2 (.conj wa wb) _ x]
      change ((values c2 x).getD wa false && (values c2 x).getD wb false) =
        (a.eval _ && b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)
  | or a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.disj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.disj wa wb) _ x j (by omega),old2 x j (by omega), old1 x j hj]
    · intro x
      rw [push_new c2 (.disj wa wb) _ x]
      change ((values c2 x).getD wa false || (values c2 x).getD wb false) =
        (a.eval _ || b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)

theorem extend_formulas {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (fs : List (Formula k)) :
    ∃ (d : Circuit n 0) (outs : List Nat), outs.length = fs.length ∧
      (∀ j ∈ outs, j < n+d.gates.length) ∧
      d.gates.length = c.gates.length+(fs.map Formula.cost).sum ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, outs.map (fun j => (values d x).getD j false) =
        fs.map (Formula.eval (fun j => (values c x).getD (w j) false)) := by
  induction fs generalizing c with
  | nil => exact ⟨c,[],rfl,by simp,by simp,fun _ _ _ => rfl,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := extend_formula c w hw f
    obtain ⟨d,outs,hlen,hout,h2,old2,ev2⟩ := ih c1 (fun j => by have := hw j; omega)
    refine ⟨d,wa::outs,by simp [hlen],?_,by simp only [List.map_cons,List.sum_cons]; omega,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hout j hj
    · intro x j hj
      rw [old2 x j (by omega),old1 x j hj]
    · intro x
      simp only [List.map_cons]
      rw [old2 x wa ha,ev1,ev2]
      have he : (fun j => (values c1 x).getD (w j) false) = (fun j => (values c x).getD (w j) false) := by
        funext j; exact old1 x (w j) (hw j)
      rw [he]

theorem compile_formulas {k m : Nat} (c : Circuit n k) (fs : Fin m → Formula k) :
    ∃ d : Circuit n m, d.size ≤ c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length ≤ c.gates.length+_
    simpa [blank] using Nat.le_of_eq hs
  · intro x j
    have h := congrArg (fun l : List Bool => l.getD j.val false) (heval x)
    have hj : j.val < outs.length := by omega
    simp [List.getD,hj,j.isLt] at h
    exact h

end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
open scoped BigOperators

namespace ParityCircuitProof
noncomputable section

def inputCircuit (n : ℕ) : Circuit n n where
  gates := []
  valid := by simp
  outputs := fun j => j.val
  outputs_valid := by simp

theorem input_eval (n : ℕ) (x : Bits n) : (inputCircuit n).eval x = x := by
  funext i
  simp [inputCircuit,Circuit.eval,List.getD,i.isLt]

def Formula.all {n : ℕ} : List (Formula n) → Formula n
  | [] => .lit true
  | a::as => .and a (all as)

theorem all_eval {n : ℕ} (x : Bits n) (fs : List (Formula n)) :
    (Formula.all fs).eval x = true ↔ ∀ f ∈ fs, f.eval x = true := by
  induction fs with
  | nil => simp [Formula.all,Formula.eval]
  | cons a as ih => simp [Formula.all,Formula.eval,ih]

theorem all_cost {n : ℕ} (fs : List (Formula n)) (k : ℕ)
    (hk : ∀ f ∈ fs, f.cost ≤ k) :
    (Formula.all fs).cost ≤ 1+(k+1)*fs.length := by
  induction fs with
  | nil => simp [Formula.all,Formula.cost]
  | cons f fs ih =>
    have hf := hk f (by simp)
    have hi := ih (fun g hg => hk g (by simp [hg]))
    simp only [Formula.all,Formula.cost,List.length_cons]
    rw [Nat.mul_succ]
    omega

variable {r : ℕ}
abbrev Port (r : ℕ) := Fin (6*r) × Fin 13

def edgeNeighbors (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) :=
  ((Finset.univ : Finset (Port r)).filter
    (fun f => nbr f.1 f.2 = nbr e.1 e.2 ∧ f ≠ e)).toList

def eligible (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) : Formula (6*r) :=
  .and (.var e.1) (Formula.all ((edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1))))

def earlierPorts (p : Fin 13) : List (Fin 13) :=
  ((Finset.univ : Finset (Fin 13)).filter (fun j => j < p)).toList

def pick (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) : Formula (6*r) :=
  .and (eligible nbr e)
    (Formula.all ((earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j)))))

def IsEligible (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) : Prop :=
  x e.1 = true ∧ ∀ f : Port r, nbr f.1 f.2 = nbr e.1 e.2 → x f.1 = true → f = e

theorem eligible_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) :
    (eligible nbr e).eval x = true ↔ IsEligible nbr x e := by
  unfold eligible IsEligible
  rw [Formula.eval,Bool.and_eq_true,all_eval]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro f hn hf
    by_contra hne
    have hm : Formula.neg (.var f.1) ∈
        (edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1)) := by
      apply List.mem_map.mpr
      exact ⟨f,by simp [edgeNeighbors,hn,hne],rfl⟩
    have := h _ hm
    simp [Formula.eval,hf] at this
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    have hf' : nbr f.1 f.2 = nbr e.1 e.2 ∧ f ≠ e := by simpa [edgeNeighbors] using hf
    have : x f.1 ≠ true := fun ht => hf'.2 (h f hf'.1 ht)
    cases hval : x f.1 <;> simp_all [Formula.eval]

theorem pick_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) :
    (pick nbr e).eval x = true ↔
      IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  unfold pick
  rw [Formula.eval,Bool.and_eq_true,eligible_eval,all_eval]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro p hp hel
    have hm : Formula.neg (eligible nbr (e.1,p)) ∈
        (earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j))) := by
      exact List.mem_map.mpr ⟨p,by simp [earlierPorts,hp],rfl⟩
    have ht := h _ hm
    change (!(eligible nbr (e.1,p)).eval x) = true at ht
    rw [eligible_eval nbr x (e.1,p) |>.mpr hel] at ht
    contradiction
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have hp' : p < e.2 := by simpa [earlierPorts] using hp
    have hn : (eligible nbr (e.1,p)).eval x ≠ true := fun ht => h p hp' ((eligible_eval nbr x _).mp ht)
    change (!(eligible nbr (e.1,p)).eval x) = true
    cases hb : (eligible nbr (e.1,p)).eval x <;> simp_all

theorem eligible_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hdeg : ∀ y : Fin r,
      ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78)
    (e : Port r) : (eligible nbr e).cost ≤ 158 := by
  have hl : (edgeNeighbors nbr e).length ≤ 78 := by
    unfold edgeNeighbors
    rw [Finset.length_toList, ← hdeg (nbr e.1 e.2)]
    exact Finset.card_le_card (by intro f hf; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hf ⊢; exact hf.1)
  have h := all_cost ((edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1))) 1
    (by intro f hf; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf; simp [Formula.cost])
  simp only [List.length_map] at h
  simp only [eligible,Formula.cost]
  omega

theorem pick_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hdeg : ∀ y : Fin r,
      ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78)
    (e : Port r) : (pick nbr e).cost ≤ 2240 := by
  have hl : (earlierPorts e.2).length ≤ 13 := by
    unfold earlierPorts
    rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have he := eligible_cost nbr hdeg e
  have h := all_cost ((earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j)))) 159
    (by intro f hf; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
        simp only [Formula.cost]; have := eligible_cost nbr hdeg (e.1,p); omega)
  simp only [List.length_map] at h
  simp only [pick,Formula.cost]
  omega

theorem round_circuit :
    ∃ C : ℕ, ∀ (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r),
      (∀ y : Fin r,
        ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78) →
      ∃ c : Circuit (6*r) ((6*r)*13), c.size ≤ C*r ∧
        ∀ (x : Bits (6*r)) (e : Port r),
          c.eval x (finProdFinEquiv e) = true ↔
            IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  refine ⟨174720,?_⟩
  intro r nbr hd
  let fs : Fin ((6*r)*13) → Formula (6*r) := fun j => pick nbr (finProdFinEquiv.symm j)
  obtain ⟨c,hsize,hval⟩ := compile_formulas (inputCircuit (6*r)) fs
  refine ⟨c,?_,?_⟩
  · have sum_le (l : List (Formula (6*r))) (hl : ∀ f ∈ l, f.cost ≤ 2240) :
        (l.map Formula.cost).sum ≤ 2240*l.length := by
      induction l with
      | nil => simp
      | cons f fs ih =>
        have hf := hl f (by simp)
        have hi := ih (fun g hg => hl g (by simp [hg]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        rw [Nat.mul_succ]
        omega
    have h := sum_le (List.ofFn fs) (by
      intro f hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact pick_cost nbr hd _)
    simp only [List.length_ofFn] at h
    change c.size ≤ 0+((List.ofFn fs).map Formula.cost).sum at hsize
    omega
  · intro x e
    rw [hval, input_eval]
    simp only [fs,Equiv.symm_apply_apply]
    exact pick_eval nbr x e
end
end ParityCircuitProof

namespace ParityCircuitProof
theorem formula_sum_le {k m : ℕ} (fs : Fin m → Formula k) (B : ℕ)
    (hb : ∀ j, (fs j).cost ≤ B) :
    ((List.ofFn fs).map Formula.cost).sum ≤ B*m := by
  have h (l : List (Formula k)) (hl : ∀ a ∈ l, a.cost ≤ B) :
      (l.map Formula.cost).sum ≤ B*l.length := by
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (by simp)
      have hs := ih (fun f hf => hl f (by simp [hf]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.mul_succ]
      omega
  simpa using h (List.ofFn fs) (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact hb j)


end ParityCircuitProof
open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section
variable {r n w : ℕ}
abbrev Flags (r : ℕ) := Bits ((6*r)*13)
abbrev Records (n w : ℕ) := Fin n → Fin w → Bool
abbrev RouteInput (r n w : ℕ) := Bits ((6*r)*13+n*w)

def flag (x : RouteInput r n w) (e : Port r) : Bool :=
  x (Fin.castAdd (n*w) (finProdFinEquiv e))
def record (x : RouteInput r n w) (a : Fin n) (k : Fin w) : Bool :=
  x (Fin.natAdd ((6*r)*13) (finProdFinEquiv (a,k)))

def incoming (nbr : Fin (6*r) → Fin 13 → Fin r) (b : Fin r) : List (Port r) :=
  ((Finset.univ : Finset (Port r)).filter (fun e => nbr e.1 e.2 = b)).toList

def Formula.any {n : ℕ} : List (Formula n) → Formula n
  | [] => .lit false
  | a::as => .or a (any as)

theorem any_eval {n : ℕ} (x : Bits n) (fs : List (Formula n)) :
    (Formula.any fs).eval x = true ↔ ∃ f ∈ fs, f.eval x = true := by
  induction fs with
  | nil => simp [Formula.any, Formula.eval]
  | cons a as ih => simp [Formula.any, Formula.eval, ih]

theorem any_cost {n : ℕ} (fs : List (Formula n)) (k : ℕ)
    (hk : ∀ f ∈ fs, f.cost ≤ k) :
    (Formula.any fs).cost ≤ 1+(k+1)*fs.length := by
  induction fs with
  | nil => simp [Formula.any, Formula.cost]
  | cons f fs ih =>
    have hf := hk f (by simp)
    have hi := ih (fun g hg => hk g (by simp [hg]))
    simp only [Formula.any,Formula.cost,List.length_cons]
    rw [Nat.mul_succ]
    omega

def forwardFormula (nbr : Fin (6*r) → Fin 13 → Fin r) (b : Fin r) (k : Fin w) :
    Formula ((6*r)*13+(6*r)*w) :=
  Formula.any ((incoming nbr b).map fun e =>
    .and (.var (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k)))))

theorem forward_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : RouteInput r (6*r) w)
    (b : Fin r) (k : Fin w) :
    (forwardFormula nbr b k).eval x = true ↔
      ∃ e : Port r, nbr e.1 e.2 = b ∧ flag x e = true ∧ record x e.1 k = true := by
  unfold forwardFormula
  rw [any_eval]
  simp only [List.mem_map, exists_exists_and_eq_and, Formula.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨e,he,hf,hv⟩
    exact ⟨e,by simpa [incoming] using he,hf,hv⟩
  · rintro ⟨e,he,hf,hv⟩
    exact ⟨e,by simp [incoming,he],hf,hv⟩

theorem forward_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) (b : Fin r) (k : Fin w) :
    (forwardFormula nbr b k).cost ≤ 157 := by
  unfold forwardFormula
  have h := any_cost ((incoming nbr b).map fun e =>
    Formula.and (.var (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k))))) 1 (by
        intro a ha
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
        simp [Formula.cost])
  simpa [incoming,hd] using h

def backwardFormula (nbr : Fin (6*r) → Fin 13 → Fin r) (a : Fin (6*r)) (k : Fin w) :
    Formula ((6*r)*13+r*w) :=
  Formula.any (List.ofFn fun p : Fin 13 =>
    .and (.var (Fin.castAdd (r*w) (finProdFinEquiv (a,p))))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (nbr a p,k)))))

theorem backward_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : RouteInput r r w)
    (a : Fin (6*r)) (k : Fin w) :
    (backwardFormula nbr a k).eval x = true ↔
      ∃ p : Fin 13, flag x (a,p) = true ∧ record x (nbr a p) k = true := by
  unfold backwardFormula
  rw [any_eval]
  constructor
  · rintro ⟨f,hf,hv⟩
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨p,by simpa [Formula.eval,flag,record] using hv⟩
  · rintro ⟨p,hp,hv⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
    change (flag x (a,p) && record x (nbr a p) k) = true
    rw [hp,hv]
    rfl

theorem backward_cost (nbr : Fin (6*r) → Fin 13 → Fin r) (a : Fin (6*r)) (k : Fin w) :
    (backwardFormula nbr a k).cost ≤ 27 := by
  unfold backwardFormula
  have h := any_cost (List.ofFn fun p : Fin 13 =>
    Formula.and (.var (Fin.castAdd (r*w) (finProdFinEquiv (a,p))))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (nbr a p,k))))) 1 (by
        intro f hf
        obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hf
        simp [Formula.cost])
  simpa using h


theorem forward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : Circuit ((6*r)*13+(6*r)*w) (r*w), c.size ≤ 157*(r*w) ∧
      ∀ (x : RouteInput r (6*r) w) (b : Fin r) (k : Fin w),
        c.eval x (finProdFinEquiv (b,k)) = true ↔
          ∃ e : Port r, nbr e.1 e.2 = b ∧ flag x e = true ∧ record x e.1 k = true := by
  let fs : Fin (r*w) → Formula ((6*r)*13+(6*r)*w) :=
    fun j => forwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 157 (by intro j; exact forward_cost nbr hd _ _)
  refine ⟨c,?_,?_⟩
  · change c.size ≤ 0+_ at hsize
    omega
  · intro x b k
    rw [he,input_eval]
    simp only [fs, Equiv.symm_apply_apply]
    exact forward_eval nbr x b k

theorem backward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r) :
    ∃ c : Circuit ((6*r)*13+r*w) ((6*r)*w), c.size ≤ 27*((6*r)*w) ∧
      ∀ (x : RouteInput r r w) (a : Fin (6*r)) (k : Fin w),
        c.eval x (finProdFinEquiv (a,k)) = true ↔
          ∃ p : Fin 13, flag x (a,p) = true ∧ record x (nbr a p) k = true := by
  let fs : Fin ((6*r)*w) → Formula ((6*r)*13+r*w) :=
    fun j => backwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 27 (by intro j; exact backward_cost nbr _ _)
  refine ⟨c,?_,?_⟩
  · change c.size ≤ 0+_ at hsize
    omega
  · intro x a k
    rw [he,input_eval]
    simp only [fs, Equiv.symm_apply_apply]
    exact backward_eval nbr x a k
end
end ParityCircuitProof
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
theorem solution (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset ((Fin (6*r) × Fin 13))).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : BoolCircuit ((6*r)*13+(6*r)*w) (r*w), c.size ≤ 157*(r*w) ∧
      ∀ (x : Qubits ((6*r)*13+(6*r)*w)) (b : Fin r) (k : Fin w),
        c.eval x (finProdFinEquiv (b,k)) = true ↔
          ∃ e : (Fin (6*r) × Fin 13), nbr e.1 e.2 = b ∧ x (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)) = true ∧ x (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k))) = true := by
  exact ParityCircuitProof.forward_route_circuit r w nbr hd
