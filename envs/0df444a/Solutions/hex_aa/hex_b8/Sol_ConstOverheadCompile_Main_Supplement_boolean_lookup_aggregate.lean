-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.boolean_lookup_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T18:18:10.129839+00:00
-- url     : https://prove2.me/submissions/50d6ef5a-2c91-4b62-93f3-cceb181708ee

import Mathlib
import Theorems.hex_d5.hex_ec.Thm_AKSSorting_Core_aks_sorting_network_log_depth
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
    ∃ d : Circuit n m, d.size  ≤  c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length  ≤  c.gates.length+_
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
    (hk : ∀ f ∈ fs, f.cost  ≤  k) :
    (Formula.all fs).cost  ≤  1+(k+1)*fs.length := by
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
    (e : Port r) : (eligible nbr e).cost  ≤  158 := by
  have hl : (edgeNeighbors nbr e).length  ≤  78 := by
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
    (e : Port r) : (pick nbr e).cost  ≤  2240 := by
  have hl : (earlierPorts e.2).length  ≤  13 := by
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
      ∃ c : Circuit (6*r) ((6*r)*13), c.size  ≤  C*r ∧
        ∀ (x : Bits (6*r)) (e : Port r),
          c.eval x (finProdFinEquiv e) = true ↔
            IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  refine ⟨174720,?_⟩
  intro r nbr hd
  let fs : Fin ((6*r)*13) → Formula (6*r) := fun j => pick nbr (finProdFinEquiv.symm j)
  obtain ⟨c,hsize,hval⟩ := compile_formulas (inputCircuit (6*r)) fs
  refine ⟨c,?_,?_⟩
  · have sum_le (l : List (Formula (6*r))) (hl : ∀ f ∈ l, f.cost  ≤  2240) :
        (l.map Formula.cost).sum  ≤  2240*l.length := by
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
    change c.size  ≤  0+((List.ofFn fs).map Formula.cost).sum at hsize
    omega
  · intro x e
    rw [hval, input_eval]
    simp only [fs,Equiv.symm_apply_apply]
    exact pick_eval nbr x e
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n k m : Nat}
def Gate.mapRefs (f : Nat → Nat) : Gate → Gate
  | .const b => .const b
  | .neg i => .neg (f i)
  | .conj i j => .conj (f i) (f j)
  | .disj i j => .disj (f i) (f j)

theorem mapped_refs (f : Nat → Nat) (g : Gate) :
    (Gate.mapRefs f g).refs = g.refs.map f := by
  cases g <;> rfl

theorem mapped_value (f : Nat → Nat) (g : Gate) (a b : List Bool)
    (h : ∀ j ∈ g.refs, a.getD (f j) false = b.getD j false) :
    (Gate.mapRefs f g).value a = g.value b := by
  cases g <;> simp_all [Gate.mapRefs, Gate.refs, Gate.value]

def rewire (c : Circuit n k) (j : Nat) : Nat :=
  if hj : j < k then c.outputs ⟨j,hj⟩ else n+c.gates.length+(j-k)

theorem rewire_bound (c : Circuit n k) (i j : Nat) (h : j < k+i) :
    rewire c j < n+c.gates.length+i := by
  unfold rewire
  split
  · have := c.outputs_valid ⟨j,‹j < k›⟩
    omega
  · omega

def compose (c : Circuit n k) (d : Circuit k m) : Circuit n m where
  gates := c.gates ++ d.gates.map (Gate.mapRefs (rewire c))
  valid := by
    intro i g hg j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hg
      exact c.valid i g hg j hj
    · rw [List.getElem?_append_right (by omega),List.getElem?_map] at hg
      cases hd : d.gates[i-c.gates.length]? with
      | none => simp [hd] at hg
      | some a =>
        simp only [hd,Option.map_some,Option.some.injEq] at hg
        subst g
        rw [mapped_refs] at hj
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
        have h := rewire_bound c (i-c.gates.length) p (d.valid _ _ hd p hp)
        omega
  outputs := fun j => rewire c (d.outputs j)
  outputs_valid := by
    intro i
    have h := rewire_bound c d.gates.length (d.outputs i) (d.outputs_valid i)
    simpa [Nat.add_assoc] using h

theorem compose_size (c : Circuit n k) (d : Circuit k m) :
    (compose c d).size = c.size+d.size := by simp [compose,Circuit.size]


theorem fold_mapped (f : Nat → Nat) (gs : List Gate) (a b : List Bool)
    (hstart : ∀ j < b.length, a.getD (f j) false = b.getD j false)
    (hbound : ∀ j < b.length, f j < a.length)
    (hmap : ∀ i, f (b.length+i) = a.length+i)
    (hvalid : ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < b.length+i) :
    ∀ j < b.length+gs.length,
      ((gs.map (Gate.mapRefs f)).foldl (fun a g => a ++ [g.value a]) a).getD (f j) false =
        (gs.foldl (fun b g => b ++ [g.value b]) b).getD j false := by
  induction gs generalizing a b with
  | nil => simpa using hstart
  | cons g gs ih =>
    have hval : (Gate.mapRefs f g).value a = g.value b := by
      apply mapped_value
      intro j hj
      exact hstart j (by simpa using hvalid 0 g (by simp) j hj)
    let a' := a ++ [(Gate.mapRefs f g).value a]
    let b' := b ++ [g.value b]
    have ha' : a'.length = a.length+1 := by simp [a']
    have hb' : b'.length = b.length+1 := by simp [b']
    have hstart' : ∀ j < b'.length, a'.getD (f j) false = b'.getD j false := by
      intro j hj
      by_cases hj' : j < b.length
      · have hf := hbound j hj'
        simp only [a',b',List.getD,List.getElem?_append_left hf,List.getElem?_append_left hj']
        exact hstart j hj'
      · have heq : j = b.length := by omega
        subst j
        have hf := hmap 0
        simp only [Nat.add_zero] at hf
        simp [a',b',hf,List.getD,hval]
    have hbound' : ∀ j < b'.length, f j < a'.length := by
      intro j hj
      by_cases hj' : j < b.length
      · have := hbound j hj'
        omega
      · have heq : j = b.length := by omega
        subst j
        have hf := hmap 0
        simp only [Nat.add_zero] at hf
        omega
    have hmap' : ∀ i, f (b'.length+i) = a'.length+i := by
      intro i
      rw [ha',hb',Nat.add_assoc,Nat.add_assoc,hmap]
    have hvalid' : ∀ i z, gs[i]? = some z → ∀ j ∈ z.refs, j < b'.length+i := by
      intro i z hz j hj
      have h := hvalid (i+1) z (by simpa using hz) j hj
      omega
    intro j hj
    have hj' : j < b'.length+gs.length := by simp only [List.length_cons] at hj; omega
    exact ih a' b' hstart' hbound' hmap' hvalid' j hj'

theorem compose_eval (c : Circuit n k) (d : Circuit k m) (x : Bits n) :
    (compose c d).eval x = d.eval (c.eval x) := by
  funext j
  let a := values c x
  let b := List.ofFn (c.eval x)
  have ha : a.length = n+c.gates.length := values_length c x
  have hb : b.length = k := by simp [b]
  have hstart : ∀ j < b.length, a.getD (rewire c j) false = b.getD j false := by
    intro j hj
    have hk : j < k := by omega
    simp [rewire,hk,b,List.getD, Circuit.eval, a, values]
  have hbound : ∀ j < b.length, rewire c j < a.length := by
    intro j hj
    have hk : j < k := by omega
    rw [ha]
    exact rewire_bound c 0 j (by omega)
  have hmap : ∀ i, rewire c (b.length+i) = a.length+i := by
    intro i
    rw [ha,hb]
    unfold rewire
    split <;> omega
  have hvalid : ∀ i g, d.gates[i]? = some g → ∀ j ∈ g.refs, j < b.length+i := by
    rw [hb]
    exact d.valid
  have he := fold_mapped (rewire c) d.gates a b hstart hbound hmap hvalid (d.outputs j)
    (by rw [hb]; exact d.outputs_valid j)
  simpa only [Circuit.eval, compose, List.foldl_append, a,b,values] using he

end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n k m : Nat}

def wireCircuit (f : Fin m → Fin n) : Circuit n m where
  gates := []
  valid := by simp
  outputs := fun j => (f j).val
  outputs_valid := by intro j; simpa using (f j).isLt

@[simp] theorem wire_size (f : Fin m → Fin n) : (wireCircuit f).size = 0 := rfl
@[simp] theorem wire_eval (f : Fin m → Fin n) (x : Bits n) :
    (wireCircuit f).eval x = x ∘ f := by
  funext j
  simp [wireCircuit,Circuit.eval,List.getD]

def pairBits (x : Bits n) (y : Bits m) : Bits (n+m) := Fin.addCases x y

@[simp] theorem pair_left (x : Bits n) (y : Bits m) (i : Fin n) :
    pairBits x y (Fin.castAdd m i) = x i := by simp [pairBits]
@[simp] theorem pair_right (x : Bits n) (y : Bits m) (i : Fin m) :
    pairBits x y (Fin.natAdd n i) = y i := by simp [pairBits]

def retainInput (c : Circuit n m) : Circuit n (n+m) where
  gates := c.gates
  valid := c.valid
  outputs := Fin.addCases (fun i => i.val) c.outputs
  outputs_valid := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simp only [Fin.addCases_left]; have := a.isLt; omega
    · simpa using c.outputs_valid b

@[simp] theorem retain_size (c : Circuit n m) : (retainInput c).size = c.size := rfl

theorem input_values (c : Circuit n m) (x : Bits n) (j : Fin n) :
    (values c x).getD j.val false = x j := by
  have h (gs : List Gate) (a : List Bool) (i : Nat) (hi : i < a.length) :
      (gs.foldl (fun a g => a ++ [g.value a]) a).getD i false = a.getD i false := by
    induction gs generalizing a with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih _ (by simp; omega)]
      simp [List.getD,List.getElem?_append_left hi]
  unfold values
  rw [h _ _ _ (by simpa using j.isLt)]
  simp [List.getD]

@[simp] theorem retain_eval (c : Circuit n m) (x : Bits n) :
    (retainInput c).eval x = pairBits x (c.eval x) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [pair_left]
    simpa [retainInput,Circuit.eval,values] using input_values c x a
  · rw [pair_right]
    simp [retainInput,Circuit.eval]

def parallel (c : Circuit n k) (d : Circuit n m) : Circuit n (k+m) :=
  compose (retainInput c) (compose (retainInput (compose (wireCircuit (Fin.castAdd k)) d))
    (wireCircuit (Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd n i)) (Fin.natAdd (n+k)))))

@[simp] theorem parallel_size (c : Circuit n k) (d : Circuit n m) :
    (parallel c d).size = c.size+d.size := by simp [parallel,compose_size]

@[simp] theorem parallel_eval (c : Circuit n k) (d : Circuit n m) (x : Bits n) :
    (parallel c d).eval x = pairBits (c.eval x) (d.eval x) := by
  simp only [parallel,compose_eval,retain_eval,wire_eval]
  have h : pairBits x (c.eval x) ∘ Fin.castAdd k = x := by funext i; simp [Function.comp_def]
  rw [h]
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [Function.comp_def,Fin.addCases_left,Fin.addCases_right]

end ParityCircuitProof

namespace ParityCircuitProof
def row {n w : ℕ} (x : Bits (n*w)) (a : Fin n) : Bits w :=
  fun k => x (finProdFinEquiv (a,k))
end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n : Nat}
-- Compare keys from most significant bit to least significant bit.
def lexLE (x : Bits n) : List (Fin n × Fin n) → Bool
  | [] => true
  | (a,b)::ps => if x a = x b then lexLE x ps else !x a

def equalFormula (a b : Fin n) : Formula n :=
  .or (.and (.var a) (.var b)) (.and (.neg (.var a)) (.neg (.var b)))

def lexFormula : List (Fin n × Fin n) → Formula n
  | [] => .lit true
  | (a,b)::ps =>
    .or (.and (.neg (.var a)) (.var b)) (.and (equalFormula a b) (lexFormula ps))

theorem equalFormula_eval (a b : Fin n) (x : Bits n) :
    (equalFormula a b).eval x = (x a == x b) := by
  cases ha : x a <;> cases hb : x b <;> simp [equalFormula,Formula.eval,ha,hb]

theorem lexFormula_eval (x : Bits n) (ps : List (Fin n × Fin n)) :
    (lexFormula ps).eval x = lexLE x ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [lexFormula,Formula.eval,equalFormula_eval,ih,lexLE]
    cases ha : x a <;> cases hb : x b <;> simp [ha,hb]

theorem lexFormula_cost (ps : List (Fin n × Fin n)) :
    (lexFormula ps).cost  ≤  12*ps.length+1 := by
  induction ps with
  | nil => simp [lexFormula, Formula.cost]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [lexFormula, equalFormula, Formula.cost, List.length_cons]
    omega

-- Binary-value interpretation of a list of bit coordinates, big endian.
def binaryValue (x : Bits n) : List (Fin n) → Nat
  | [] => 0
  | a::as => (if x a then 2^as.length else 0)+binaryValue x as

theorem binaryValue_lt (x : Bits n) (as : List (Fin n)) :
    binaryValue x as < 2^as.length := by
  induction as with
  | nil => simp [binaryValue]
  | cons a as ih =>
    simp only [binaryValue,List.length_cons,Nat.pow_succ]
    cases ha : x a <;> simp [ha] <;> omega

theorem lexLE_value (x : Bits n) (ps : List (Fin n × Fin n)) :
    lexLE x ps = true ↔ binaryValue x (ps.map Prod.fst)  ≤  binaryValue x (ps.map Prod.snd) := by
  induction ps with
  | nil => simp [lexLE,binaryValue]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have h1 := binaryValue_lt x (ps.map Prod.fst)
    have h2 := binaryValue_lt x (ps.map Prod.snd)
    simp only [List.length_map] at h1 h2
    simp only [lexLE,List.map_cons,binaryValue,List.length_map]
    cases ha : x a <;> cases hb : x b <;> simp [ha,hb,ih] <;> omega

end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def key {w : ℕ} (ks : List (Fin w)) (a : Bits w) : ℕ := binaryValue a ks

def cmpBits {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) : Bool :=
  lexLE x (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))

theorem binary_row {n w : ℕ} (x : Bits (n*w)) (a : Fin n) (ks : List (Fin w)) :
    binaryValue x (ks.map fun j => finProdFinEquiv (a,j)) = key ks (row x a) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [binaryValue,key,row,ih]; rfl

theorem cmpBits_iff {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) :
    cmpBits ks a b x = true ↔ key ks (row x a)  ≤  key ks (row x b) := by
  unfold cmpBits
  rw [lexLE_value]
  simp only [List.map_map,Function.comp_def,binary_row]

def switchRows {n w : ℕ} (a b : Fin n) (x : Bits (n*w)) : Bits (n*w) :=
  fun j => let p := finProdFinEquiv.symm j
    row x (if p.1 = a then b else if p.1 = b then a else p.1) p.2

def cmpRows {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) : Bits (n*w) :=
  if cmpBits ks a b x then x else switchRows a b x

def selectFormula {n : ℕ} (cond a b : Fin n) : Formula n :=
  .or (.and (.var cond) (.var a)) (.and (.neg (.var cond)) (.var b))

theorem selectFormula_eval {n : ℕ} (x : Bits n) (c a b : Fin n) :
    (selectFormula c a b).eval x = if x c then x a else x b := by
  cases h : x c <;> simp [selectFormula,Formula.eval,h]

def changedFormula {n w : ℕ} (a b : Fin n) (j : Fin (n*w)) : Formula (n*w+1) :=
  let p := finProdFinEquiv.symm j
  if p.1 = a then selectFormula (Fin.natAdd (n*w) 0) (Fin.castAdd 1 j)
    (Fin.castAdd 1 (finProdFinEquiv (b,p.2)))
  else if p.1 = b then selectFormula (Fin.natAdd (n*w) 0) (Fin.castAdd 1 j)
    (Fin.castAdd 1 (finProdFinEquiv (a,p.2)))
  else .var (Fin.castAdd 1 j)

theorem changed_eval {n w : ℕ} (a b : Fin n) (x : Bits (n*w)) (c : Bits 1)
    (j : Fin (n*w)) :
    (changedFormula a b j).eval (pairBits x c) =
      if c 0 then x j else switchRows a b x j := by
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective j
  simp only [changedFormula,switchRows,Equiv.symm_apply_apply]
  by_cases ha : i = a
  · simp [ha,selectFormula_eval,row]
  · by_cases hb : i = b
    · subst i; simp [ha,selectFormula_eval,row]
    · simp [ha,hb,Formula.eval,row]

theorem sum_ofFn_nat {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem changed_cost {n w : ℕ} (a b : Fin n) :
    ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum  ≤  8*w := by
  classical
  rw [show ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum =
      ∑ j : Fin (n*w), (changedFormula (w:=w) a b j).cost by
        rw [List.map_ofFn,sum_ofFn_nat]; rfl]
  have h (j : Fin (n*w)) : (changedFormula (w:=w) a b j).cost  ≤ 
      (if (finProdFinEquiv.symm j).1 = a then 4 else 0) +
      (if (finProdFinEquiv.symm j).1 = b then 4 else 0) := by
    unfold changedFormula selectFormula
    split <;> split <;> simp_all [Formula.cost]
  apply (Finset.sum_le_sum fun j _ => h j).trans
  rw [Finset.sum_add_distrib]
  have hs (a : Fin n) : (∑ j : Fin (n*w), if (finProdFinEquiv.symm j).1 = a then (4:ℕ) else 0) = 4*w := by
    have hEq := Equiv.sum_comp (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w))
      (fun j => if (finProdFinEquiv.symm j).1 = a then (4:ℕ) else 0)
    rw [← hEq]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have he (i : Fin n) : (∑ j : Fin w, if i = a then (4:ℕ) else 0) = (if i = a then 4*w else 0) := by
      by_cases hi : i = a <;> simp [hi,Nat.mul_comm]
    simp_rw [he]
    simp [Finset.sum_ite_eq']
  rw [hs a,hs b]
  omega

theorem compare_circuit (n w : ℕ) (ks : List (Fin w)) (a b : Fin n) :
    ∃ c : Circuit (n*w) (n*w), c.size  ≤  12*ks.length+1+8*w ∧
      ∀ x : Bits (n*w), c.eval x = cmpRows ks a b x := by
  let fs : Fin 1 → Formula (n*w) :=
    fun _ => lexFormula (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  obtain ⟨d,hd,he⟩ := compile_formulas (inputCircuit (n*w)) fs
  let pre := retainInput d
  obtain ⟨c,hc,hce⟩ := compile_formulas pre (changedFormula a b)
  have hs := changed_cost (w:=w) a b
  have hb := lexFormula_cost (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  simp only [List.length_map] at hb
  have hd' : d.size  ≤  12*ks.length+1 := by
    have hi : (inputCircuit (n*w)).size = 0 := rfl
    simp [fs,hi] at hd
    omega
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  d.size + _ at hc
    omega
  · intro x
    funext j
    rw [hce,retain_eval,changed_eval,he,input_eval,cmpRows]
    simp [fs,lexFormula_eval,cmpBits]
    split <;> simp_all

def runComparators {n w : ℕ} (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    Bits (n*w) := ps.foldl (fun y p => cmpRows ks p.1 p.2 y) x

theorem runComparators_circuit (n w : ℕ) (ks : List (Fin w)) (ps : List (Fin n × Fin n)) :
    ∃ c : Circuit (n*w) (n*w), c.size  ≤  (12*ks.length+1+8*w)*ps.length ∧
      ∀ x, c.eval x = runComparators ks ps x := by
  induction ps with
  | nil => exact ⟨inputCircuit _,by rfl,fun x => input_eval _ x⟩
  | cons p ps ih =>
    obtain ⟨d,hd,he⟩ := compare_circuit n w ks p.1 p.2
    obtain ⟨c,hc,hce⟩ := ih
    refine ⟨compose d c,?_,?_⟩
    · rw [compose_size,List.length_cons,Nat.mul_succ]
      omega
    · intro x
      rw [compose_eval,hce,he]
      rfl

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section
variable {n w : ℕ}

def keyRows (ks : List (Fin w)) (x : Bits (n*w)) : Fin n → ℕ :=
  fun a => key ks (row x a)

def cmpNat (a b : Fin n) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if i=a then min (x a) (x b) else if i=b then max (x a) (x b) else x i

theorem switch_row (a b i : Fin n) (x : Bits (n*w)) :
    row (switchRows a b x) i = row x (Equiv.swap a b i) := by
  funext k
  simp only [row,switchRows,Equiv.symm_apply_apply]
  by_cases ha : i=a
  · subst i; simp
  · by_cases hb : i=b
    · subst i; simp [ha,Equiv.swap_apply_right]
    · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem cmp_key (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) :
    keyRows ks (cmpRows ks a b x) = cmpNat a b (keyRows ks x) := by
  funext i
  by_cases h : cmpBits ks a b x = true
  · have hle := (cmpBits_iff ks a b x).mp h
    simp only [cmpRows,h,if_true, keyRows, cmpNat]
    by_cases ha : i=a
    · subst i; simp [min_eq_left hle]
    · by_cases hb : i=b
      · subst i; simp [ha,max_eq_right hle]
      · simp [ha,hb]
  · have hgt : key ks (row x b) < key ks (row x a) :=
      lt_of_not_ge (fun hh => h ((cmpBits_iff ks a b x).mpr hh))
    have hne : a ≠ b := by intro hab; subst b; exact (lt_irrefl _ hgt)
    rw [cmpRows,if_neg h]
    simp only [keyRows,cmpNat,switch_row]
    by_cases ha : i=a
    · subst i; simp [min_eq_right hgt.le]
    · by_cases hb : i=b
      · subst i; simp [ha,max_eq_left hgt.le]
      · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem run_key (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    keyRows ks (runComparators ks ps x) = ps.foldl (fun y p => cmpNat p.1 p.2 y) (keyRows ks x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    change keyRows ks (runComparators ks ps (cmpRows ks p.1 p.2 x)) = _
    rw [ih,cmp_key]
    rfl

theorem run_perm (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    ∃ e : Equiv.Perm (Fin n), ∀ a, row (runComparators ks ps x) a = row x (e a) := by
  induction ps generalizing x with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨e,he⟩ := ih (cmpRows ks p.1 p.2 x)
    by_cases h : cmpBits ks p.1 p.2 x = true
    · refine ⟨e,?_⟩
      intro a
      exact (he a).trans (by simp [cmpRows,h])
    · refine ⟨e.trans (Equiv.swap p.1 p.2),?_⟩
      intro a
      exact (he a).trans (by simp [cmpRows,h,switch_row])

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof AKSSorting.Core
namespace ParityCircuitProof
noncomputable section

theorem cmpNat_exchange {n : ℕ} (a b : Fin n) (x : Fin n → ℕ) :
    cmpNat a b x = compareExchange a b x := by
  funext j
  by_cases hab : a=b
  · subst b
    by_cases hj : j=a <;> simp [cmpNat,compareExchange,Function.update_apply,hj]
  · by_cases ha : j=a
    · subst j; simp [cmpNat,compareExchange,Function.update_apply,hab]
    · by_cases hb : j=b
      · subst j; simp [cmpNat,compareExchange,Function.update_apply,ha]
      · simp [cmpNat,compareExchange,Function.update_apply,ha,hb]

theorem fold_flatten_eval {n : ℕ} (ls : List (List (Fin n × Fin n))) (x : Fin n → ℕ) :
    ls.flatten.foldl (fun y p => cmpNat p.1 p.2 y) x =
      ls.foldl (fun y L => ComparatorNetwork.evalLayer L y) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatten_cons,List.foldl_append,List.foldl_cons]
    rw [ih]
    simp [ComparatorNetwork.evalLayer,cmpNat_exchange]

theorem key_foldl_acc {w : ℕ} (x : Bits w) (ks : List (Fin w)) (s : ℕ) :
    ks.foldl (fun r a => 2*r+(if x a then 1 else 0)) s =
      2^ks.length*s+binaryValue x ks := by
  induction ks generalizing s with
  | nil => simp [binaryValue]
  | cons a ks ih =>
    rw [List.foldl_cons,ih]
    simp only [binaryValue,List.length_cons,pow_succ]
    cases h : x a <;> simp [h,Nat.mul_add,Nat.mul_assoc] <;> omega

theorem key_foldl {w : ℕ} (ks : List (Fin w)) (x : Bits w) :
    key ks x = ks.foldl (fun r a => 2*r+(if x a then 1 else 0)) 0 := by
  rw [key_foldl_acc]
  simp [key]

theorem aks_record_sort
    (haks : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2  ≤  n → ∃ N : ComparatorNetwork n,
      (N.depth : ℝ)  ≤  c * Real.logb 2 n ∧
      (N.size : ℝ)  ≤  c * n * Real.logb 2 n ∧ N.Sorts) :
    ∃ K : ℕ, 1  ≤  K ∧ ∀ (n w : ℕ) (ks : List (Fin w)),
      ∃ c : Circuit (n*w) (n*w),
        c.size  ≤  K*(12*ks.length+1+8*w)*n*(Nat.clog 2 n) ∧
        ∀ x : Bits (n*w),
          Monotone (keyRows ks (c.eval x)) ∧
          ∃ e : Equiv.Perm (Fin n), ∀ a, row (c.eval x) a = row x (e a) := by
  obtain ⟨C,hC,haks⟩ := haks
  obtain ⟨K,hK⟩ := exists_nat_gt C
  refine ⟨K,by exact_mod_cast lt_trans hC hK,?_⟩
  intro n w ks
  by_cases hn : 2  ≤  n
  · obtain ⟨N,_,hs,hN⟩ := haks n hn
    obtain ⟨c,hc,he⟩ := runComparators_circuit n w ks N.layers.flatten
    have hlog : Real.logb 2 (n:ℝ)  ≤  (Nat.clog 2 n : ℝ) := by
      rw [← Real.natCeil_logb_natCast 2 n]
      exact Nat.le_ceil _
    have hg : (N.size : ℝ)  ≤  (K:ℝ)*(n:ℝ)*(Nat.clog 2 n : ℝ) := calc
      _  ≤  C * n * Real.logb 2 n := hs
      _  ≤  C*n*(Nat.clog 2 n : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _  ≤  (K:ℝ)*n*(Nat.clog 2 n : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK.le (by positivity)) (by positivity)
    have hg' : N.size  ≤  K*n*Nat.clog 2 n := by exact_mod_cast hg
    have hlen : N.layers.flatten.length = N.size := by simp [ComparatorNetwork.size,List.length_flatten]
    refine ⟨c,?_,?_⟩
    · rw [hlen] at hc
      apply hc.trans
      have hh := Nat.mul_le_mul_left (12*ks.length+1+8*w) hg'
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
    · intro x
      rw [he]
      refine ⟨?_,run_perm ks N.layers.flatten x⟩
      rw [run_key,fold_flatten_eval]
      exact hN ℕ (keyRows ks x)
  · refine ⟨inputCircuit _,by simp [inputCircuit,Circuit.size],?_⟩
    intro x
    rw [input_eval]
    refine ⟨?_,⟨Equiv.refl _,fun _ => rfl⟩⟩
    intro a b _
    have hab : a=b := by apply Fin.ext; have := a.isLt; have := b.isLt; omega
    rw [hab]

end
end ParityCircuitProof

namespace ParityCircuitProof
theorem formula_sum_le {k m : ℕ} (fs : Fin m → Formula k) (B : ℕ)
    (hb : ∀ j, (fs j).cost  ≤  B) :
    ((List.ofFn fs).map Formula.cost).sum  ≤  B*m := by
  have h (l : List (Formula k)) (hl : ∀ a ∈ l, a.cost  ≤  B) :
      (l.map Formula.cost).sum  ≤  B*l.length := by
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

def boolOp {n : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) : Formula n :=
  .or
    (.and (.var a) (.or (.and (.var b) (.lit (op true true))) (.and (.neg (.var b)) (.lit (op true false)))))
    (.and (.neg (.var a)) (.or (.and (.var b) (.lit (op false true))) (.and (.neg (.var b)) (.lit (op false false)))))

theorem boolOp_eval {n : ℕ} (op : Bool → Bool → Bool) (x : Bits n) (a b : Fin n) :
    (boolOp op a b).eval x = op (x a) (x b) := by
  cases ha : x a <;> cases hb : x b <;> simp [boolOp,Formula.eval,ha,hb]

theorem boolOp_cost {n : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) :
    (boolOp op a b).cost = 16 := by rfl

def eqKeyFormula {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n) : Formula (n*k+n*v) :=
  Formula.all (ks.map fun j => equalFormula
    (Fin.castAdd (n*v) (finProdFinEquiv (a,j))) (Fin.castAdd (n*v) (finProdFinEquiv (b,j))))

theorem eqKeyFormula_eval {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) :
    (eqKeyFormula (v:=v) ks a b).eval (pairBits keys vals) = true ↔
      ∀ j ∈ ks, row keys a j = row keys b j := by
  unfold eqKeyFormula
  rw [all_eval]
  simp [equalFormula_eval,row]

theorem eqKeyFormula_cost {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n) :
    (eqKeyFormula (v:=v) ks a b).cost  ≤  1+6*ks.length := by
  unfold eqKeyFormula
  have h := all_cost (ks.map fun j => equalFormula
    (Fin.castAdd (n*v) (finProdFinEquiv (a,j))) (Fin.castAdd (n*v) (finProdFinEquiv (b,j)))) 5 (by
      intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      rfl)
  simpa using h

def updatePayload {n v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (c : Bool) (vals : Bits (n*v)) : Bits (n*v) :=
  fun j => let p := finProdFinEquiv.symm j
    if p.1 = a ∧ c = true then op (row vals a p.2) (row vals b p.2) else vals j

def updateFormula {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (j : Fin (n*k+n*v)) : Formula ((n*k+n*v)+1) :=
  Fin.addCases
    (fun i => Formula.var (Fin.castAdd 1 (Fin.castAdd (n*v) i)))
    (fun i =>
      let p := finProdFinEquiv.symm i
      let u := Fin.castAdd 1 (Fin.natAdd (n*k) i)
      let t := Fin.castAdd 1 (Fin.natAdd (n*k) (finProdFinEquiv (b,p.2)))
      let c := Fin.natAdd (n*k+n*v) (0 : Fin 1)
      if p.1 = a then
        .or (.and (.var c) (boolOp op u t)) (.and (.neg (.var c)) (.var u))
      else .var u) j

theorem updateFormula_eval {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (c : Bits 1) (j : Fin (n*k+n*v)) :
    (updateFormula op a b j).eval (pairBits (pairBits keys vals) c) =
      pairBits keys (updatePayload op a b (c 0) vals) j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [updateFormula,Formula.eval]
  · obtain ⟨⟨u,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin v ≃ Fin (n*v)).surjective i
    simp only [updateFormula,Fin.addCases_right,Equiv.symm_apply_apply,pair_right,updatePayload]
    by_cases h : u = a
    · subst u
      simp only [if_pos rfl,Formula.eval,boolOp_eval,pair_left,pair_right,true_and]
      cases hc : c 0 <;> simp [hc,row,Formula.eval,boolOp_eval]
    · simp [h,Formula.eval]

theorem updateFormula_cost {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) :
    ((List.ofFn (updateFormula (k:=k) (v:=v) op a b)).map Formula.cost).sum  ≤  20*v := by
  rw [List.map_ofFn,sum_ofFn_nat]
  rw [Fin.sum_univ_add]
  simp only [Function.comp_def,updateFormula,Fin.addCases_left,Fin.addCases_right,Formula.cost]
  simp only [Finset.sum_const_zero,Nat.zero_add]
  have h (j : Fin (n*v)) : (if (finProdFinEquiv.symm j).1 = a then
      Formula.or (Formula.and (Formula.var (Fin.natAdd (n*k+n*v) (0:Fin 1)))
        (boolOp op (Fin.castAdd 1 (Fin.natAdd (n*k) j))
          (Fin.castAdd 1 (Fin.natAdd (n*k) (finProdFinEquiv (b,(finProdFinEquiv.symm j).2))))))
        (Formula.and (Formula.neg (Formula.var (Fin.natAdd (n*k+n*v) (0:Fin 1))))
          (Formula.var (Fin.castAdd 1 (Fin.natAdd (n*k) j))))
      else Formula.var (Fin.castAdd 1 (Fin.natAdd (n*k) j))).cost =
        if (finProdFinEquiv.symm j).1 = a then 20 else 0 := by
    split <;> simp_all [Formula.cost,boolOp_cost]
  simp_rw [h]
  have hEq := Equiv.sum_comp (finProdFinEquiv : Fin n × Fin v ≃ Fin (n*v))
    (fun j => if (finProdFinEquiv.symm j).1 = a then (20:ℕ) else 0)
  rw [← hEq]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have he (i : Fin n) : (∑ j : Fin v, if i = a then (20:ℕ) else 0) = (if i = a then 20*v else 0) := by
    by_cases hi : i = a <;> simp [hi,Nat.mul_comm]
  simp_rw [he]
  simp

theorem adjacent_update_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b : Fin n) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  1+6*ks.length+20*v ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)),
        c.eval (pairBits keys vals) =
          pairBits keys (updatePayload op a b (decide (∀ j ∈ ks, row keys a j = row keys b j)) vals) := by
  classical
  let fs : Fin 1 → Formula (n*k+n*v) := fun _ => eqKeyFormula ks a b
  obtain ⟨d,hd,he⟩ := compile_formulas (inputCircuit (n*k+n*v)) fs
  let pre := retainInput d
  obtain ⟨c,hc,hce⟩ := compile_formulas pre (updateFormula op a b)
  have hs := updateFormula_cost (k:=k) (v:=v) op a b
  have hb := eqKeyFormula_cost (v:=v) ks a b
  have hd' : d.size  ≤  1+6*ks.length := by
    have hi : (inputCircuit (n*k+n*v)).size = 0 := rfl
    simp [fs,hi] at hd
    omega
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  d.size + _ at hc
    omega
  · intro keys vals
    funext j
    rw [hce,retain_eval,updateFormula_eval,he,input_eval]
    have h : (eqKeyFormula (v:=v) ks a b).eval (pairBits keys vals) =
        decide (∀ j ∈ ks, row keys a j = row keys b j) := by
      apply Bool.eq_iff_iff.mpr
      rw [eqKeyFormula_eval]
      simp
    rw [show fs 0 = eqKeyFormula (v:=v) ks a b from rfl,h]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

theorem binaryValue_eq_iff {k : ℕ} (x y : Bits k) (ks : List (Fin k)) :
    binaryValue x ks = binaryValue y ks ↔ ∀ a ∈ ks, x a = y a := by
  induction ks with
  | nil => simp [binaryValue]
  | cons a ks ih =>
    have h1 := binaryValue_lt x ks
    have h2 := binaryValue_lt y ks
    simp only [binaryValue,List.mem_cons,forall_eq_or_imp]
    cases hx : x a <;> cases hy : y a <;> simp [hx,hy,← ih] <;> omega

theorem keyEq_iff {n k : ℕ} (ks : List (Fin k)) (keys : Bits (n*k)) (a b : Fin n) :
    (∀ j ∈ ks, row keys a j = row keys b j) ↔ keyRows ks keys a = keyRows ks keys b := by
  exact (binaryValue_eq_iff _ _ _).symm

def updateByKey {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) : Bits (n*v) :=
  updatePayload op a b (decide (keyRows ks keys a = keyRows ks keys b)) vals

theorem update_row {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b i : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (j : Fin v) :
    row (updateByKey ks op a b keys vals) i j =
      if i = a ∧ keyRows ks keys a = keyRows ks keys b then op (row vals a j) (row vals b j)
      else row vals i j := by
  simp only [row,updateByKey,updatePayload,Equiv.symm_apply_apply,decide_eq_true_eq]

-- Forward steps (i,i-1), in increasing order i=1,...,n-1.
def forwardSteps (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i => if hi : 0 < i.val then
      some (i,⟨i.val-1,by omega⟩) else none

def backwardSteps (n : ℕ) : List (Fin n × Fin n) :=
  ((forwardSteps n).map fun p => (p.2,p.1)).reverse

def runUpdates {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (ps : List (Fin n × Fin n)) (keys : Bits (n*k)) (vals : Bits (n*v)) : Bits (n*v) :=
  ps.foldl (fun y p => updateByKey ks op p.1 p.2 keys y) vals

theorem updates_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (ps : List (Fin n × Fin n)) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*ps.length ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)),
        c.eval (pairBits keys vals) = pairBits keys (runUpdates ks op ps keys vals) := by
  induction ps with
  | nil => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | cons p ps ih =>
    obtain ⟨d,hd,he⟩ := adjacent_update_circuit n k v ks op p.1 p.2
    obtain ⟨c,hc,hce⟩ := ih
    refine ⟨compose d c,?_,?_⟩
    · rw [compose_size,List.length_cons,Nat.mul_succ]
      omega
    · intro keys vals
      rw [compose_eval,he,hce]
      simp [runUpdates,updateByKey,keyEq_iff]

-- A version indexed by a natural prefix length, making the scan invariant transparent.
def prefixRun {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (keys : Bits (n*k)) (vals : Bits (n*v)) : ℕ → Bits (n*v)
  | 0 => vals
  | t+1 =>
      if ht : t+1 < n then
        updateByKey ks op ⟨t+1,ht⟩ ⟨t,by omega⟩ keys (prefixRun ks op keys vals t)
      else prefixRun ks op keys vals t

def prefixSet {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => a  ≤  i ∧ keys a = keys i

theorem prefixSet_succ_eq {n : ℕ} (keys : Fin n → ℕ) (i j : Fin n)
    (hij : j.val = i.val+1) (h : keys i = keys j) :
    prefixSet keys j = insert j (prefixSet keys i) := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_insert]
  change (a.val  ≤  j.val ∧ keys a = keys j) ↔ a=j ∨ a.val  ≤  i.val ∧ keys a = keys i
  rw [h]
  constructor
  · rintro ⟨ha,hk⟩
    by_cases he : a=j
    · exact Or.inl he
    · right
      refine ⟨?_,hk⟩
      have hn : a.val ≠ j.val := fun hh => he (Fin.ext hh)
      omega
  · rintro (rfl|⟨ha,hk⟩)
    · simp
    · exact ⟨by omega,hk⟩

theorem prefixSet_succ_ne {n : ℕ} (keys : Fin n → ℕ) (hm : Monotone keys)
    (i j : Fin n) (hij : j.val = i.val+1) (h : keys i ≠ keys j) :
    prefixSet keys j = {j} := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨ha,hk⟩
    by_contra hne
    have hn : a.val ≠ j.val := fun hh => hne (Fin.ext hh)
    have hai : a  ≤  i := by change a.val  ≤  i.val; change a.val  ≤  j.val at ha; omega
    have hij' : i  ≤  j := by change i.val  ≤  j.val; omega
    exact h (Nat.le_antisymm (hm hij') (hk ▸ hm hai))
  · rintro rfl; simp

theorem prefixSet_zero {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) (hi : i.val=0) :
    prefixSet keys i = {i} := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨ha,_⟩
    apply Fin.ext
    change a.val  ≤  i.val at ha
    omega
  · rintro rfl; simp

theorem prefixRun_spec {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (hm : Monotone (keyRows ks keys))
    (t : ℕ) :
    ∀ (i : Fin n) (j : Fin v), row (prefixRun ks op keys vals t) i j =
      if i.val  ≤  t then (prefixSet (keyRows ks keys) i).fold op false (fun a => row vals a j)
      else row vals i j := by
  induction t with
  | zero =>
    intro i j
    by_cases hi : i.val=0
    · rw [prefixRun,if_pos (by omega),prefixSet_zero _ i hi]
      simp [hid]
    · rw [prefixRun,if_neg (by omega)]
  | succ t ih =>
    intro i j
    by_cases ht : t+1<n
    · let a : Fin n := ⟨t+1,ht⟩
      let b : Fin n := ⟨t,by omega⟩
      rw [prefixRun,dif_pos ht,update_row]
      by_cases hi : i=a
      · subst i
        change (if a=a ∧ keyRows ks keys a = keyRows ks keys b then _ else _) = _
        have ha1 : a.val  ≤  t+1 := by simp [a]
        by_cases heq : keyRows ks keys a = keyRows ks keys b
        · rw [if_pos ⟨rfl,heq⟩, if_pos ha1, ih a j, ih b j]
          have ha : ¬(a.val ≤ t) := by dsimp [a]; omega
          have hb : b.val ≤ t := by simp [b]
          rw [if_neg ha,if_pos hb,prefixSet_succ_eq _ b a rfl heq.symm]
          rw [Finset.fold_insert]
          intro hmem
          have hh := (Finset.mem_filter.mp hmem).2.1
          change a.val  ≤  b.val at hh
          dsimp [a,b] at hh
          omega
        · rw [if_neg (by intro h; exact heq h.2),if_pos ha1,ih a j]
          have ha : ¬(a.val ≤ t) := by dsimp [a]; omega
          rw [if_neg ha,prefixSet_succ_ne _ hm b a rfl (Ne.symm heq)]
          simp [hid]
      · rw [if_neg (by intro h; exact hi h.1),ih i j]
        have hh : i.val ≠ t+1 := fun h => hi (Fin.ext h)
        by_cases hi' : i.val  ≤  t
        · simp [hi',show i.val ≤ t+1 by omega]
        · simp [hi',show ¬(i.val ≤ t+1) by omega]
    · rw [prefixRun,dif_neg ht,ih i j]
      have hlt := i.isLt
      simp [show i.val ≤ t by omega,show i.val ≤ t+1 by omega]


def groupSet {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => keys a = keys i

theorem group_eq_prefix_last {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) (hi : i.val+1=n) :
    groupSet keys i = prefixSet keys i := by
  ext a
  simp only [groupSet,prefixSet,mem_filter,mem_univ,true_and]
  have ha := a.isLt
  have hle : a  ≤  i := by change a.val  ≤  i.val; omega
  simp [hle]

theorem group_eq_prefix_ne {n : ℕ} (keys : Fin n → ℕ) (hm : Monotone keys)
    (i j : Fin n) (hij : j.val = i.val+1) (hne : keys i ≠ keys j) :
    groupSet keys i = prefixSet keys i := by
  ext a
  simp only [groupSet,prefixSet,mem_filter,mem_univ,true_and]
  constructor
  · intro ha
    refine ⟨?_,ha⟩
    by_contra hn
    have hji : i  ≤  j := by change i.val  ≤  j.val; omega
    have hja : j  ≤  a := by change j.val  ≤  a.val; change ¬(a.val ≤ i.val) at hn; omega
    exact hne (Nat.le_antisymm (hm hji) (ha ▸ hm hja))
  · exact And.right

def suffixRun {n k v : ℕ} (ks : List (Fin k)) (keys : Bits (n*k)) (pref : Bits (n*v)) :
    ℕ → Bits (n*v)
  | 0 => pref
  | t+1 =>
    if ht : t+1<n then
      updateByKey ks (fun _ b => b) ⟨n-2-t,by omega⟩ ⟨n-1-t,by omega⟩ keys
        (suffixRun ks keys pref t)
    else suffixRun ks keys pref t

theorem suffixRun_spec {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (keys : Bits (n*k)) (vals pref : Bits (n*v)) (hm : Monotone (keyRows ks keys))
    (hpref : ∀ i j, row pref i j =
      (prefixSet (keyRows ks keys) i).fold op false (fun a => row vals a j)) (t : ℕ) :
    ∀ (i : Fin n) (j : Fin v), row (suffixRun ks keys pref t) i j =
      if n-1-i.val ≤ t then (groupSet (keyRows ks keys) i).fold op false (fun a => row vals a j)
      else row pref i j := by
  induction t with
  | zero =>
    intro i j
    rw [suffixRun]
    by_cases hi : n-1-i.val ≤ 0
    · rw [if_pos hi,hpref,group_eq_prefix_last _ i (by have := i.isLt; omega)]
    · rw [if_neg hi]
  | succ t ih =>
    intro i j
    by_cases ht : t+1<n
    · let a : Fin n := ⟨n-2-t,by omega⟩
      let b : Fin n := ⟨n-1-t,by omega⟩
      rw [suffixRun,dif_pos ht,update_row]
      by_cases hi : i=a
      · subst i
        change (if a=a ∧ keyRows ks keys a = keyRows ks keys b then _ else _) = _
        have ha1 : n-1-a.val ≤ t+1 := by dsimp [a]; omega
        have ha : ¬(n-1-a.val ≤ t) := by dsimp [a]; omega
        have hb : n-1-b.val ≤ t := by dsimp [b]; omega
        by_cases heq : keyRows ks keys a = keyRows ks keys b
        · rw [if_pos ⟨rfl,heq⟩,if_pos ha1]
          change row (suffixRun ks keys pref t) b j = _
          rw [ih b j,if_pos hb]
          have hset : groupSet (keyRows ks keys) b = groupSet (keyRows ks keys) a := by
            simp [groupSet,heq]
          rw [hset]
        · rw [if_neg (by intro h; exact heq h.2),if_pos ha1,ih a j,if_neg ha,hpref]
          rw [group_eq_prefix_ne _ hm a b (by dsimp [a,b]; omega) heq]
      · rw [if_neg (by intro h; exact hi h.1),ih i j]
        have hh : i.val ≠ n-2-t := fun h => hi (Fin.ext h)
        by_cases hi' : n-1-i.val ≤ t
        · simp [hi',show n-1-i.val ≤ t+1 by omega]
        · simp [hi',show ¬(n-1-i.val ≤ t+1) by omega]
    · rw [suffixRun,dif_neg ht,ih i j]
      have hlt := i.isLt
      simp [show n-1-i.val ≤ t by omega,show n-1-i.val ≤ t+1 by omega]

theorem prefix_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool) (t : ℕ) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*t ∧
      ∀ keys vals, c.eval (pairBits keys vals) = pairBits keys (prefixRun ks op keys vals t) := by
  induction t with
  | zero => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases ht : t+1<n
    · obtain ⟨d,hd,hde⟩ := adjacent_update_circuit n k v ks op ⟨t+1,ht⟩ ⟨t,by omega⟩
      refine ⟨compose c d,?_,?_⟩
      · rw [compose_size,Nat.mul_succ]; omega
      · intro keys vals
        rw [compose_eval,he,hde,prefixRun,dif_pos ht]
        simp [updateByKey,keyEq_iff]
    · refine ⟨c,?_,?_⟩
      · rw [Nat.mul_succ]; omega
      · intro keys vals
        rw [he,prefixRun,dif_neg ht]

theorem suffix_circuit (n k v : ℕ) (ks : List (Fin k)) (t : ℕ) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*t ∧
      ∀ keys vals, c.eval (pairBits keys vals) = pairBits keys (suffixRun ks keys vals t) := by
  induction t with
  | zero => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases ht : t+1<n
    · obtain ⟨d,hd,hde⟩ := adjacent_update_circuit n k v ks (fun _ b => b)
        ⟨n-2-t,by omega⟩ ⟨n-1-t,by omega⟩
      refine ⟨compose c d,?_,?_⟩
      · rw [compose_size,Nat.mul_succ]; omega
      · intro keys vals
        rw [compose_eval,he,hde,suffixRun,dif_pos ht]
        simp [updateByKey,keyEq_iff]
    · refine ⟨c,?_,?_⟩
      · rw [Nat.mul_succ]; omega
      · intro keys vals
        rw [he,suffixRun,dif_neg ht]

theorem segment_aggregate (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit (n*k+n*v) (n*v), c.size  ≤  2*(1+6*ks.length+20*v)*n ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)), Monotone (keyRows ks keys) →
        ∀ i j, row (c.eval (pairBits keys vals)) i j =
          (groupSet (keyRows ks keys) i).fold op false (fun a => row vals a j) := by
  obtain ⟨p,hp,hpe⟩ := prefix_circuit n k v ks op n
  obtain ⟨s,hs,hse⟩ := suffix_circuit n k v ks n
  let c := compose p (compose s (wireCircuit (Fin.natAdd (n*k))))
  refine ⟨c,?_,?_⟩
  · simp [c,compose_size,Nat.mul_assoc]; omega
  · intro keys vals hm i j
    let pref := prefixRun ks op keys vals n
    have hpre (a : Fin n) (b : Fin v) :
        row pref a b = (prefixSet (keyRows ks keys) a).fold op false (fun a => row vals a b) := by
      have h := prefixRun_spec ks op hid keys vals hm n a b
      rw [if_pos (by have := a.isLt; omega)] at h
      exact h
    have hce : c.eval (pairBits keys vals) = suffixRun ks keys pref n := by
      simp [c,compose_eval,hpe,hse,pref,Function.comp_def]
    rw [hce,suffixRun_spec ks op keys vals pref hm hpre n i j,if_pos (by omega)]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def allKeys (n : ℕ) : List (Fin n) := List.ofFn id

theorem allKeys_length (n : ℕ) : (allKeys n).length = n := by simp [allKeys]

def bitNat {n : ℕ} (b : Bits n) : ℕ := ∑ i : Fin n, if b i then 2^(n-1-i.val) else 0

theorem binaryValue_all {n : ℕ} (x : Bits n) : binaryValue x (allKeys n) = bitNat x := by
  induction n with
  | zero => simp [allKeys,binaryValue,bitNat]
  | succ n ih =>
    unfold allKeys
    rw [List.ofFn_succ]
    simp only [id_eq,binaryValue,List.length_ofFn]
    have h : binaryValue x (List.ofFn Fin.succ) = binaryValue (fun i : Fin n => x i.succ) (allKeys n) := by
      have hm : List.ofFn (Fin.succ : Fin n → Fin (n+1)) = (allKeys n).map Fin.succ := by
        simp [allKeys,List.map_ofFn,Function.comp_def]
      rw [hm]
      induction allKeys n with
      | nil => rfl
      | cons a as ih => simp [binaryValue,ih]
    rw [h,ih]
    unfold bitNat
    rw [Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ]
    have h : n - 1 - i.val = n+1-1-(i.val+1) := by omega
    rw [h]

theorem key_all {n : ℕ} (x : Bits n) : key (allKeys n) x = bitNat x := binaryValue_all x

-- A width-limited encoding, whose exact numeric value is recovered by the key.
def encode : (n : ℕ) → ℕ → Bits n
  | 0, _ => Fin.elim0
  | n+1, k => Fin.cases (decide (2^n  ≤  k)) (encode n (if 2^n  ≤  k then k-2^n else k))

theorem bitNat_encode (n k : ℕ) (h : k < 2^n) : bitNat (encode n k) = k := by
  induction n generalizing k with
  | zero =>
    have hk : k=0 := by simpa using h
    simp [bitNat,hk]
  | succ n ih =>
    unfold bitNat
    rw [Fin.sum_univ_succ]
    simp only [encode,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,decide_eq_true_eq,Nat.add_sub_cancel,Nat.sub_zero]
    have h' (u : ℕ) : (∑ i : Fin n, if encode n u i then 2^(n-i.succ.val) else 0) = bitNat (encode n u) := by
      unfold bitNat
      apply Finset.sum_congr rfl
      intro i _
      have hi : n-i.succ.val = n-1-i.val := by simp only [Fin.val_succ]; omega
      rw [hi]
    rw [h']
    rw [pow_succ] at h
    by_cases hk : 2^n  ≤  k
    · simp only [hk,if_true]
      rw [ih _ (by omega)]
      omega
    · simp only [hk,if_false,Nat.zero_add]
      exact ih _ (by omega)

theorem key_encode (n k : ℕ) (h : k<2^n) : key (allKeys n) (encode n k) = k := by
  rw [key_all,bitNat_encode _ _ h]

theorem key_injective_all {n : ℕ} : Function.Injective (key (allKeys n)) := by
  intro x y h
  have hh := (binaryValue_eq_iff x y (allKeys n)).mp h
  funext i
  exact hh i (by simp [allKeys,List.mem_ofFn])

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def flattenRows {n w : ℕ} (x : Fin n → Bits w) : Bits (n*w) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem row_flatten {n w : ℕ} (x : Fin n → Bits w) (a : Fin n) :
    row (flattenRows x) a = x a := by
  funext i
  simp only [row,flattenRows,Equiv.symm_apply_apply]

@[simp] theorem flatten_row {n w : ℕ} (x : Bits (n*w)) : flattenRows (row x) = x := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective i
  simp only [row,flattenRows,Equiv.symm_apply_apply]

def leftRows {n k v : ℕ} (x : Bits (n*(k+v))) : Bits (n*k) :=
  flattenRows (fun a i => row x a (Fin.castAdd v i))

def rightRows {n k v : ℕ} (x : Bits (n*(k+v))) : Bits (n*v) :=
  flattenRows (fun a i => row x a (Fin.natAdd k i))

def joinRows {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) : Bits (n*(k+v)) :=
  flattenRows (fun a => pairBits (row x a) (row y a))

@[simp] theorem left_join {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    leftRows (joinRows x y) = x := by
  simp [leftRows,joinRows]
@[simp] theorem right_join {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    rightRows (joinRows x y) = y := by
  simp [rightRows,joinRows]

def leftRowsCircuit (n k v : ℕ) : Circuit (n*(k+v)) (n*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (p.1,Fin.castAdd v p.2))
def rightRowsCircuit (n k v : ℕ) : Circuit (n*(k+v)) (n*v) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (p.1,Fin.natAdd k p.2))
def joinRowsCircuit (n k v : ℕ) : Circuit (n*k+n*v) (n*(k+v)) :=
  wireCircuit (fun j =>
    let p := finProdFinEquiv.symm j
    Fin.addCases (fun i => Fin.castAdd (n*v) (finProdFinEquiv (p.1,i)))
      (fun i => Fin.natAdd (n*k) (finProdFinEquiv (p.1,i))) p.2)

@[simp] theorem leftRows_size (n k v : ℕ) : (leftRowsCircuit n k v).size = 0 := rfl
@[simp] theorem rightRows_size (n k v : ℕ) : (rightRowsCircuit n k v).size = 0 := rfl
@[simp] theorem joinRows_size (n k v : ℕ) : (joinRowsCircuit n k v).size = 0 := rfl
@[simp] theorem leftRows_eval {n k v : ℕ} (x : Bits (n*(k+v))) :
    (leftRowsCircuit n k v).eval x = leftRows x := by
  rw [leftRowsCircuit,wire_eval]; rfl
@[simp] theorem rightRows_eval {n k v : ℕ} (x : Bits (n*(k+v))) :
    (rightRowsCircuit n k v).eval x = rightRows x := by
  rw [rightRowsCircuit,wire_eval]; rfl
@[simp] theorem joinRows_eval {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    (joinRowsCircuit n k v).eval (pairBits x y) = joinRows x y := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (k+v) ≃ Fin (n*(k+v))).surjective i
  simp only [joinRowsCircuit,wire_eval,Function.comp_def,Equiv.symm_apply_apply,joinRows,flattenRows]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) j <;> simp [row]

theorem key_map {a b : ℕ} (x : Bits b) (f : Fin a → Fin b) (ks : List (Fin a)) :
    key (ks.map f) x = key ks (x ∘ f) := by
  unfold key
  induction ks with
  | nil => rfl
  | cons i is ih => simp [binaryValue,ih,Function.comp_def]

def keysLeft (k v : ℕ) : List (Fin (k+v)) := (allKeys k).map (Fin.castAdd v)
def keysRight (k v : ℕ) : List (Fin (k+v)) := (allKeys v).map (Fin.natAdd k)
@[simp] theorem keysLeft_length (k v : ℕ) : (keysLeft k v).length = k := by simp [keysLeft,allKeys]
@[simp] theorem keysRight_length (k v : ℕ) : (keysRight k v).length = v := by simp [keysRight,allKeys]

theorem key_left {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    keyRows (keysLeft k v) x a = keyRows (allKeys k) (leftRows x) a := by
  unfold keyRows keysLeft leftRows
  rw [key_map,row_flatten]
  rfl
theorem key_right {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    keyRows (keysRight k v) x a = keyRows (allKeys v) (rightRows x) a := by
  unfold keyRows keysRight rightRows
  rw [key_map,row_flatten]
  rfl

def tagRows (n l : ℕ) : Bits (n*l) := flattenRows (fun a : Fin n => encode l a.val)

theorem tagged_keys (n l : ℕ) (hn : n  ≤  2^l) (a : Fin n) :
    keyRows (allKeys l) (tagRows n l) a = a.val := by
  unfold keyRows tagRows
  rw [row_flatten,key_encode]
  exact a.isLt.trans_le hn

theorem constantCircuit (n m : ℕ) (x : Bits m) :
    ∃ c : Circuit n m, c.size  ≤  m ∧ ∀ y, c.eval y = x := by
  let fs : Fin m → Formula n := fun j => .lit (x j)
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit n) fs
  refine ⟨c,?_,?_⟩
  · have hs : (inputCircuit n).size = 0 := rfl
    have h := formula_sum_le fs 1 (fun j => by rfl)
    omega
  · intro y
    funext j
    rw [he]
    rfl
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def Sorter (K : ℕ) : Prop :=
  ∀ (n w : ℕ) (ks : List (Fin w)), ∃ c : Circuit (n*w) (n*w),
    c.size  ≤  K*(12*ks.length+1+8*w)*n*Nat.clog 2 n ∧
    ∀ x : Bits (n*w), Monotone (keyRows ks (c.eval x)) ∧
      ∃ e : Equiv.Perm (Fin n), ∀ a, row (c.eval x) a = row x (e a)

theorem fold_perm_group {n k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (keys keys' : Bits (n*k)) (vals vals' : Bits (n*v))
    (e : Equiv.Perm (Fin n))
    (hk : ∀ a, row keys' a = row keys (e a))
    (hv : ∀ a, row vals' a = row vals (e a)) (a : Fin n) (j : Fin v) :
    (groupSet (keyRows (allKeys k) keys') a).fold op false (fun b => row vals' b j) =
      (groupSet (keyRows (allKeys k) keys) (e a)).fold op false (fun b => row vals b j) := by
  classical
  have heq : (groupSet (keyRows (allKeys k) keys') a).image e =
      groupSet (keyRows (allKeys k) keys) (e a) := by
    ext b
    change b ∈ (groupSet (keyRows (allKeys k) keys') a).image e ↔ b ∈ groupSet (keyRows (allKeys k) keys) (e a)
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c,hc,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hh := (Finset.mem_filter.mp hc).2
      simpa only [keyRows,hk] using hh
    · intro hb
      obtain ⟨c,rfl⟩ := e.surjective b
      have hh := (Finset.mem_filter.mp hb).2
      refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      simpa only [keyRows,hk] using hh
  rw [← heq,Finset.fold_image e.injective.injOn]
  apply Finset.fold_congr
  intro b _
  simp [hv]

theorem row_left {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    row (leftRows x) a = row x a ∘ Fin.castAdd v := by simp [leftRows,Function.comp_def]
theorem row_right {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    row (rightRows x) a = row x a ∘ Fin.natAdd k := by simp [rightRows,Function.comp_def]

theorem left_perm {n k v : ℕ} (x y : Bits (n*(k+v))) (e : Equiv.Perm (Fin n))
    (h : ∀ a, row y a = row x (e a)) (a : Fin n) :
    row (leftRows y) a = row (leftRows x) (e a) := by rw [row_left,row_left,h]
theorem right_perm {n k v : ℕ} (x y : Bits (n*(k+v))) (e : Equiv.Perm (Fin n))
    (h : ∀ a, row y a = row x (e a)) (a : Fin n) :
    row (rightRows y) a = row (rightRows x) (e a) := by rw [row_right,row_right,h]

theorem group_aggregate (K : ℕ) (hsort : Sorter K) (n k v : ℕ) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit (n*k+n*v) (n*v),
      c.size  ≤  n*Nat.clog 2 n +
        K*(12*k+1+8*(Nat.clog 2 n+(k+v)))*n*Nat.clog 2 n +
        2*(1+6*k+20*v)*n +
        K*(12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v))*n*Nat.clog 2 n ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)) (a : Fin n) (j : Fin v),
        row (c.eval (pairBits keys vals)) a j =
          (groupSet (keyRows (allKeys k) keys) a).fold op false (fun b => row vals b j) := by
  let l := Nat.clog 2 n
  let ks : List (Fin (l+(k+v))) := (keysLeft k v).map (Fin.natAdd l)
  have hks : ks.length = k := by simp [ks]
  obtain ⟨tag,ht,hte⟩ := constantCircuit (n*k+n*v) (n*l) (tagRows n l)
  let pack := compose (parallel tag (joinRowsCircuit n k v)) (joinRowsCircuit n l (k+v))
  obtain ⟨s,hs,hse⟩ := hsort n (l+(k+v)) ks
  obtain ⟨agg,ha,hae⟩ := segment_aggregate n k v (allKeys k) op hid
  let split := parallel (leftRowsCircuit n k v) (rightRowsCircuit n k v)
  let data := compose (rightRowsCircuit n l (k+v)) (compose split agg)
  let recombine := compose (parallel (leftRowsCircuit n l (k+v)) data) (joinRowsCircuit n l v)
  obtain ⟨u,hu,hue⟩ := hsort n (l+v) (keysLeft l v)
  let c := compose pack (compose s (compose recombine (compose u (rightRowsCircuit n l v))))
  refine ⟨c,?_,?_⟩
  · have hpack : pack.size  ≤  n*l := by simpa [pack,compose_size] using ht
    have hre : recombine.size = agg.size := by simp [recombine,data,split,compose_size]
    simp only [c,compose_size,rightRows_size,Nat.add_zero]
    rw [hre]
    simp only [allKeys_length] at ha
    rw [hks] at hs
    simp only [keysLeft_length] at hu
    simpa only [Nat.add_assoc,l] using Nat.add_le_add hpack (Nat.add_le_add hs (Nat.add_le_add ha hu))
  · intro keys vals a j
    let packed := joinRows (tagRows n l) (joinRows keys vals)
    have hp : pack.eval (pairBits keys vals) = packed := by simp [pack,compose_eval,hte,packed]
    let sorted := s.eval packed
    obtain ⟨hsm,e,he⟩ := hse packed
    change Monotone (keyRows ks sorted) at hsm
    change ∀ a, row sorted a = row packed (e a) at he
    let tags := leftRows sorted
    let y := rightRows sorted
    let keys' := leftRows y
    let vals' := rightRows y
    have htag (b : Fin n) : row tags b = row (tagRows n l) (e b) := by
      unfold tags
      rw [left_perm packed sorted e he,left_join]
    have hy (b : Fin n) : row y b = row (joinRows keys vals) (e b) := by
      unfold y
      rw [right_perm packed sorted e he,right_join]
    have hk (b : Fin n) : row keys' b = row keys (e b) := by
      unfold keys'
      rw [row_left,hy,← row_left,left_join]
    have hv (b : Fin n) : row vals' b = row vals (e b) := by
      unfold vals'
      rw [row_right,hy,← row_right,right_join]
    have hkm : Monotone (keyRows (allKeys k) keys') := by
      intro b d hbd
      have h := hsm hbd
      have hkey (b : Fin n) : keyRows ks sorted b = keyRows (allKeys k) keys' b := by
        change key ((keysLeft k v).map (Fin.natAdd l)) (row sorted b) = _
        rw [key_map,← row_right]
        exact key_left y b
      rwa [hkey,hkey] at h
    let results := agg.eval (pairBits keys' vals')
    have hres (b : Fin n) (i : Fin v) : row results b i =
        (groupSet (keyRows (allKeys k) keys) (e b)).fold op false (fun d => row vals d i) := by
      exact (hae keys' vals' hkm b i).trans (fold_perm_group op keys keys' vals vals' e hk hv b i)
    let combined := joinRows tags results
    have hre : recombine.eval sorted = combined := by
      simp [recombine,data,split,compose_eval,combined,tags,results,keys',vals',y]
    let out := u.eval combined
    obtain ⟨hum,p,hp'⟩ := hue combined
    change Monotone (keyRows (keysLeft l v) out) at hum
    change ∀ b, row out b = row combined (p b) at hp'
    have htags (b : Fin n) : keyRows (keysLeft l v) out b = (e (p b)).val := by
      rw [key_left]
      unfold keyRows
      rw [left_perm combined out p hp',left_join]
      change key (allKeys l) (row tags (p b)) = _
      rw [htag]
      exact tagged_keys n l (Nat.le_pow_clog (by decide) n) _
    have hmono : Monotone (p.trans e) := by
      intro b d hbd
      have h := hum hbd
      rw [htags,htags] at h
      exact h
    have hstrict := hmono.strictMono_of_injective (p.trans e).injective
    have heq : e (p a) = a := le_antisymm (hstrict.le_id a) (hstrict.id_le a)
    have hfinal : c.eval (pairBits keys vals) = rightRows out := by
      simp only [c,compose_eval,hp,hre,rightRows_eval,out,sorted,combined]
    rw [hfinal,right_perm combined out p hp',right_join,hres,heq]

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def concatRows {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) : Bits ((m+q)*k) :=
  flattenRows (Fin.addCases (row x) (row y))

@[simp] theorem concat_left {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) (a : Fin m) :
    row (concatRows x y) (Fin.castAdd q a) = row x a := by simp [concatRows]
@[simp] theorem concat_right {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) (a : Fin q) :
    row (concatRows x y) (Fin.natAdd m a) = row y a := by simp [concatRows]

def concatRowsCircuit (m q k : ℕ) : Circuit (m*k+q*k) ((m+q)*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    Fin.addCases (fun a => Fin.castAdd (q*k) (finProdFinEquiv (a,p.2)))
      (fun a => Fin.natAdd (m*k) (finProdFinEquiv (a,p.2))) p.1)

@[simp] theorem concatRows_size (m q k : ℕ) : (concatRowsCircuit m q k).size = 0 := rfl
@[simp] theorem concatRows_eval {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) :
    (concatRowsCircuit m q k).eval (pairBits x y) = concatRows x y := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin (m+q) × Fin k ≃ Fin ((m+q)*k)).surjective i
  simp only [concatRowsCircuit,wire_eval,Function.comp_def,Equiv.symm_apply_apply,concatRows,flattenRows]
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [row]

def takeRowsCircuit (m q k : ℕ) : Circuit ((m+q)*k) (m*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (Fin.castAdd q p.1,p.2))

@[simp] theorem takeRows_size (m q k : ℕ) : (takeRowsCircuit m q k).size = 0 := rfl
theorem takeRows_eval {m q k : ℕ} (x : Bits ((m+q)*k)) (a : Fin m) :
    row ((takeRowsCircuit m q k).eval x) a = row x (Fin.castAdd q a) := by
  funext j
  simp only [takeRowsCircuit,wire_eval,Function.comp_def,row,Equiv.symm_apply_apply]

def zeros (n : ℕ) : Bits n := fun _ => false

theorem fold_group_zero_left {m q k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b)
    (labels : Bits (m*k)) (query : Bits (q*k)) (vals : Bits (q*v)) (a : Fin m) (j : Fin v) :
    (groupSet (keyRows (allKeys k) (concatRows labels query)) (Fin.castAdd q a)).fold op false
      (fun b => row (concatRows (zeros (m*v)) vals) b j) =
    (Finset.univ.filter (fun b : Fin q => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)).fold op false
      (fun b => row vals b j) := by
  classical
  let S := groupSet (keyRows (allKeys k) (concatRows labels query)) (Fin.castAdd q a)
  let T := (Finset.univ : Finset (Fin q)).filter
    (fun b => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)
  let f := fun b => row (concatRows (zeros (m*v)) vals) b j
  have hz (b : Fin m) : f (Fin.castAdd q b) = false := by unfold f; rw [concat_left]; rfl
  have hT : T.image (Fin.natAdd m) = S.filter (fun b => m  ≤  b.val) := by
    ext b
    rw [Finset.mem_image,Finset.mem_filter]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) b
    · have hc := c.isLt
      constructor
      · rintro ⟨d,_,hd⟩
        have hh := congrArg Fin.val hd
        simp at hh
        omega
      · intro h; have hh := h.2; simp at hh; omega
    · constructor
      · rintro ⟨d,hd,he⟩
        have hde : d = c := by
          apply Fin.ext
          have h := congrArg Fin.val he
          simp at h
          omega
        subst d
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
        have ht := (Finset.mem_filter.mp hd).2
        simpa [S,keyRows] using ht
      · intro h
        refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        have ht := (Finset.mem_filter.mp h.1).2
        simpa [keyRows] using ht
  have hfilter : ∀ U : Finset (Fin (m+q)), U.fold op false f =
      (U.filter (fun b => m  ≤  b.val)).fold op false f := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert b U hb ih =>
      rw [Finset.fold_insert hb]
      by_cases h : m  ≤  b.val
      · rw [Finset.filter_insert,if_pos h,Finset.fold_insert (by simp [hb]),ih]
      · rw [Finset.filter_insert,if_neg h,ih]
        have hb' : b.val < m := by omega
        let c : Fin m := ⟨b.val,hb'⟩
        have he : Fin.castAdd q c = b := Fin.ext rfl
        rw [← he,hz]
        exact (Std.Commutative.comm (op:=op) _ _).trans (hid _)
  change S.fold op false f = _
  rw [hfilter S,← hT,Finset.fold_image (Fin.natAdd_injective q m).injOn]
  apply Finset.fold_congr
  intro b _
  simp [f,Function.comp_def]

def AggregateBound (K n k v : ℕ) : ℕ :=
  n*Nat.clog 2 n +
  K*(12*k+1+8*(Nat.clog 2 n+(k+v)))*n*Nat.clog 2 n +
  2*(1+6*k+20*v)*n +
  K*(12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v))*n*Nat.clog 2 n

theorem lookup_aggregate (K : ℕ) (hsort : Sorter K) (m q k v : ℕ)
    (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit ((q*k+q*v)+m*k) (m*v), c.size  ≤  m*v+AggregateBound K (m+q) k v ∧
      ∀ (query : Bits (q*k)) (vals : Bits (q*v)) (labels : Bits (m*k)) (a : Fin m) (j : Fin v),
        row (c.eval (pairBits (pairBits query vals) labels)) a j =
        (Finset.univ.filter (fun b : Fin q => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)).fold op false
          (fun b => row vals b j) := by
  let z := q*k+q*v
  let input := z+m*k
  let queryC : Circuit input (q*k) :=
    wireCircuit (fun j => Fin.castAdd (m*k) (Fin.castAdd (q*v) j))
  let valsC : Circuit input (q*v) :=
    wireCircuit (fun j => Fin.castAdd (m*k) (Fin.natAdd (q*k) j))
  let labelsC : Circuit input (m*k) := wireCircuit (Fin.natAdd z)
  obtain ⟨zeroC,hzero,hze⟩ := constantCircuit input (m*v) (zeros (m*v))
  let keyC := compose (parallel labelsC queryC) (concatRowsCircuit m q k)
  let valC := compose (parallel zeroC valsC) (concatRowsCircuit m q v)
  obtain ⟨agg,ha,hae⟩ := group_aggregate K hsort (m+q) k v op hid
  let c := compose (parallel keyC valC) (compose agg (takeRowsCircuit m q v))
  refine ⟨c,?_,?_⟩
  · simp [c,keyC,valC,labelsC,queryC,valsC,compose_size]
    exact Nat.add_le_add hzero ha
  · intro query vals labels a j
    have hkey : keyC.eval (pairBits (pairBits query vals) labels) = concatRows labels query := by
      simp [keyC,labelsC,queryC,compose_eval,Function.comp_def,z]
    have hval : valC.eval (pairBits (pairBits query vals) labels) = concatRows (zeros (m*v)) vals := by
      simp [valC,valsC,compose_eval,hze,Function.comp_def]
    simp only [c,compose_eval,parallel_eval,hkey,hval,takeRows_eval,hae]
    exact fold_group_zero_left op hid labels query vals a j
end
end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
theorem solution :
  ∃ K : ℕ, 1  ≤  K ∧
  ∀ (m q k v : ℕ) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op], (∀ b, op b false = b) →
  ∃ c : BoolCircuit ((q*k+q*v)+m*k) (m*v),
    c.size  ≤  m*v+(m+q)*Nat.clog 2 (m+q) +
      K*(12*k+1+8*(Nat.clog 2 (m+q)+(k+v)))*(m+q)*Nat.clog 2 (m+q) +
      2*(1+6*k+20*v)*(m+q) +
      K*(12*Nat.clog 2 (m+q)+1+8*(Nat.clog 2 (m+q)+v))*(m+q)*Nat.clog 2 (m+q) ∧
    ∀ (query : Qubits (q*k)) (vals : Qubits (q*v)) (labels : Qubits (m*k)) (a : Fin m) (j : Fin v),
      c.eval (Fin.addCases (Fin.addCases query vals) labels) (finProdFinEquiv (a,j)) =
      (Finset.univ.filter (fun b : Fin q =>
        (∑ l : Fin k, if query (finProdFinEquiv (b,l)) then 2^(k-1-l.val) else 0 : ℕ) =
        (∑ l : Fin k, if labels (finProdFinEquiv (a,l)) then 2^(k-1-l.val) else 0 : ℕ))).fold op false
          (fun b => vals (finProdFinEquiv (b,j))) := by
  obtain ⟨K,hK,h⟩ := ParityCircuitProof.aks_record_sort AKSSorting.Core.aks_sorting_network_log_depth
  refine ⟨K,hK,?_⟩
  intro m q k v op _ _ hid
  obtain ⟨c,hc,he⟩ := ParityCircuitProof.lookup_aggregate K h m q k v op hid
  refine ⟨c,?_,?_⟩
  · simpa only [ParityCircuitProof.AggregateBound,Nat.add_assoc] using hc
  · intro query vals labels a j
    have hh := he query vals labels a j
    simp only [ParityCircuitProof.keyRows,ParityCircuitProof.key_all,ParityCircuitProof.bitNat,ParityCircuitProof.row,ParityCircuitProof.pairBits] at hh
    exact hh
