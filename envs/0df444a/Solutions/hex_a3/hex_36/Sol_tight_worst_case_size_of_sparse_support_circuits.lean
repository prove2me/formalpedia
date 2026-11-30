-- Prove2me | solution 1 for tight_worst_case_size_of_sparse_support_circuits
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:40:31.38005+00:00
-- url     : https://prove2.me/submissions/0b85386d-123d-46fb-a556-d3977ef5e88b

import Definitions.hex_b5.hex_87.Def_B66P0401
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open SparseSupportCircuit

/-- Acceptance is pointwise characterized by membership in the finite support. -/
theorem accepted_iff (m s : ℕ) (code : CircuitCode m s) (x : Input m) :
    x ∈ accepted code ↔ evalCircuit code x = true := by
  simp [accepted]

/-- The support of a truth table is a subset of the complete input space. -/
theorem support_subset_univ (m : ℕ) (f : Table m) : support f ⊆ Finset.univ :=
  Finset.filter_subset _ _

theorem support_card_le (m : ℕ) (f : Table m) : (support f).card ≤ 2 ^ m := by
  calc
    (support f).card ≤ Finset.univ.card :=
      Finset.card_le_card (support_subset_univ m f)
    _ = 2 ^ m := by simp [Input, Fintype.card_fun]

/-- The pinned coarse encoding count is exactly the number of circuit codes:
each slot has one constant/wire/negation/binary AND/binary OR choice, and the
output wire is chosen from the input-and-gate wire space. -/
theorem circuitFamily_card (m s : ℕ) :
    Fintype.card (CircuitFamily m s) = descriptionBound m s := by
  have h (w : ℕ) : Fintype.card (Gate w)=2+2*w+2*w^2 := by
    rw [←Fintype.card_congr (Gate.proxyTypeEquiv w)]
    simp
    ring
  rw [descriptionBound,show Fintype.card (CircuitFamily m s)=
      Fintype.card (Fin s→Gate (m+s))*Fintype.card (Fin (m+s)) from Fintype.card_prod _ _]
  simp [Fintype.card_fun,h]

/-- A circuit with `s` slots can realize at most as many distinct accepting
supports as there are descriptions. This is the counting half of the sparse
support lower-bound argument, stated for the actual pinned circuit model. -/
theorem accepted_supports_card_le (m s : ℕ) :
    (Finset.univ.image (fun code : CircuitFamily m s => accepted code)).card
      ≤ descriptionBound m s := by
  calc
    (Finset.univ.image (fun code : CircuitFamily m s => accepted code)).card
        ≤ Finset.univ.card := Finset.card_image_le
    _ = descriptionBound m s := by
      exact Finset.card_univ.trans (circuitFamily_card m s)

/-- The layer of all `K`-point supports in the `m`-bit input space has
`(2^m).choose K` members (including the empty layer when `K > 2^m`). -/
theorem supports_layer_card (m K : ℕ) :
    (Finset.univ.powersetCard K : Finset (Finset (Input m))).card =
      (2 ^ m).choose K := by
  simp [Input, Fintype.card_fun, Finset.card_powersetCard]

/-- If the number of `K`-point supports exceeds the number of circuit
descriptions, some such support is not accepted by any size-`s` circuit in
the pinned circuit model. The statement is for exact slot count `s`. -/
theorem exists_unrepresented_support (m s K : ℕ)
    (hcount : (2 ^ m).choose K > descriptionBound m s) :
    ∃ S ∈ (Finset.univ.powersetCard K : Finset (Finset (Input m))),
      ∀ code : CircuitFamily m s, accepted code ≠ S := by
  classical
  let represented : Finset (Finset (Input m)) :=
    Finset.univ.image (fun code : CircuitFamily m s => accepted code)
  have hlayer : (Finset.univ.powersetCard K : Finset (Finset (Input m))).card =
      (2 ^ m).choose K := supports_layer_card m K
  have hbound : represented.card ≤ descriptionBound m s := by
    exact accepted_supports_card_le m s
  by_contra h
  have hall : ∀ S ∈ (Finset.univ.powersetCard K : Finset (Finset (Input m))),
      S ∈ represented := by
    intro S hS
    by_contra hnot
    exact h ⟨S, hS, fun code heq => hnot (Finset.mem_image.mpr ⟨code, Finset.mem_univ _, heq⟩)⟩
  have hcard : (Finset.univ.powersetCard K : Finset (Finset (Input m))).card ≤
      represented.card := by
    apply Finset.card_le_card
    intro S hS
    exact hall S hS
  rw [hlayer] at hcard
  omega

open scoped BigOperators
open SparseSupportCircuit

private theorem choices_le_choose (k b N : ℕ) (h : k*b≤N) : b^k≤N.choose k := by
  classical
  let p (i : Fin k × Fin b) : Fin N := Fin.castLE h (finProdFinEquiv i)
  have hp : Function.Injective p := (Fin.castLE_injective h).comp finProdFinEquiv.injective
  let f (v : Fin k→Fin b) : Finset (Fin N) := Finset.univ.image fun i => p (i,v i)
  have hfcard (v : Fin k→Fin b) : (f v).card=k := by
    change (Finset.univ.image fun i => p (i,v i)).card=k
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j e
      exact congrArg Prod.fst (hp e)
  have hinj : Function.Injective f := by
    intro v w e
    funext i
    have hi : p (i,v i) ∈ f w := by rw [←e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j,_,eq⟩ := Finset.mem_image.1 hi
    have H := hp eq
    have J : j=i := congrArg Prod.fst H
    subst j
    exact (congrArg Prod.snd H).symm
  have subset : (Finset.univ.image f) ⊆ (Finset.univ.powersetCard k : Finset (Finset (Fin N))) := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,hfcard v⟩
  have C := Finset.card_le_card subset
  simpa [Finset.card_image_of_injective _ hinj,Fintype.card_fun,Finset.card_powersetCard] using C

private theorem choose_lower {m K : ℕ} (h : K^2≤2^m) : 2^(m/2*K)≤(2^m).choose K := by
  have B : K≤2^((m+1)/2) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).1
    calc
      K^2 ≤ 2^m := h
      _ ≤ 2^(((m+1)/2)*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_mul _ _ _
  have D := Nat.mul_le_mul_right (2^(m/2)) B
  rw [←pow_add, show (m+1)/2+m/2=m by omega] at D
  rw [pow_mul]
  exact choices_le_choose K (2^(m/2)) (2^m) D

private theorem description_power_bound {m K s : ℕ} (mp : 0<m) (kp : 0<K) (sb : s≤m*K) :
    descriptionBound m s≤(m+K)^(7*s+2) := by
  let N := m+K
  let w := m+s
  have N2 : 2≤N := by dsimp [N]; omega
  have wp : 0<w := by dsimp [w]; omega
  have wb : w≤N^2 := by
    dsimp [w,N]
    have M := Nat.mul_le_mul_left m (show 1≤m by omega)
    nlinarith only [sb,M]
  have wi : w≤w^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left w wp
  have w2 : 1≤w^2 := wp.trans_le wi
  have poly : 2+2*w+2*w^2 ≤ N^7 := by
    calc
      _ ≤ 6*w^2 := by omega
      _ ≤ N^3*(N^2)^2 := by
        have H : 6≤N^3 := by
          exact (show (6:ℕ)≤2^3 by decide).trans (Nat.pow_le_pow_left N2 3)
        exact Nat.mul_le_mul H (Nat.pow_le_pow_left wb 2)
      _ = _ := by rw [←pow_mul,←pow_add]
  calc
    descriptionBound m s = (2+2*w+2*w^2)^s*w := rfl
    _ ≤ (N^7)^s*N^2 := Nat.mul_le_mul (Nat.pow_le_pow_left poly s) wb
    _ = (m+K)^(7*s+2) := by rw [←pow_mul,←pow_add]

private def smallSupports (m s : ℕ) : Finset (Finset (Input m)) :=
  Finset.univ.biUnion fun t : Fin (s+1) => Finset.univ.image (fun C : CircuitCode m t.val => accepted C)

private theorem small_supports_power_bound {m K s : ℕ} (mp : 0<m) (kp : 0<K) (sb : s≤m*K) :
    (smallSupports m s).card ≤ (m+K)^(7*s+4) := by
  have H (t : Fin (s+1)) : (Finset.univ.image (fun C : CircuitCode m t.val=>accepted C)).card ≤
      (m+K)^(7*s+2) := by
    have ts : t.val≤s := by omega
    exact ((accepted_supports_card_le m t.val).trans (description_power_bound mp kp (ts.trans sb))).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have Z : s+1≤(m+K)^2 := by
    have P := Nat.mul_pos mp kp
    nlinarith only [P,sb]
  calc
    (smallSupports m s).card ≤ ∑ t : Fin (s+1),(Finset.univ.image (fun C : CircuitCode m t.val=>accepted C)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin (s+1),(m+K)^(7*s+2) := Finset.sum_le_sum fun t _ => H t
    _ = (s+1)*(m+K)^(7*s+2) := by simp
    _ ≤ (m+K)^2*(m+K)^(7*s+2) := Nat.mul_le_mul_right _ Z
    _ = _ := by rw [←pow_add]; congr 1 <;> omega

/-- If the two exponents satisfy the strict displayed gap, some K-point
support cannot be realized by any circuit of at most s gate slots. The
counting argument uses the union over all small sizes, not padding. -/
theorem quantitative_sparse_obstruction {m K s : ℕ} (mp : 0<m) (kp : 0<K)
    (sparse : K^2≤2^m) (gap : (7*s+4)*((m+K).log2+1)<(m/2)*K) :
    ∃ S : Finset (Input m), S.card=K ∧
      ∀ t≤s, ∀ C : CircuitCode m t, accepted C≠S := by
  have sb : s≤m*K := by
    have A := Nat.mul_le_mul_left (7*s+4) (show 1≤(m+K).log2+1 by omega)
    have B := Nat.mul_le_mul_right K (show m/2≤m by omega)
    rw [Nat.mul_one] at A
    omega
  have upper := small_supports_power_bound mp kp sb
  have L : m+K≤2^((m+K).log2+1) :=
    ((Nat.log2_lt (by omega : m+K≠0)).1 (by omega)).le
  have strong : (smallSupports m s).card < (2^m).choose K := by
    calc
      _ ≤ (m+K)^(7*s+4) := upper
      _ ≤ (2^((m+K).log2+1))^(7*s+4) := Nat.pow_le_pow_left L _
      _ < 2^((m/2)*K) := by rw [←pow_mul,Nat.mul_comm ((m+K).log2+1)]; exact Nat.pow_lt_pow_right (by decide) gap
      _ ≤ _ := choose_lower sparse
  classical
  let all := (Finset.univ.powersetCard K : Finset (Finset (Input m)))
  have insufficient : ¬all ⊆ smallSupports m s := by
    intro H
    have C := Finset.card_le_card H
    change (Finset.univ.powersetCard K : Finset (Finset (Input m))).card≤_ at C
    rw [supports_layer_card] at C
    omega
  rw [Finset.not_subset] at insufficient
  obtain ⟨S,hS,hno⟩ := insufficient
  refine ⟨S,(Finset.mem_powersetCard.1 hS).2,?_⟩
  intro t ht C e
  apply hno
  exact Finset.mem_biUnion.2 ⟨⟨t,by omega⟩,Finset.mem_univ _,Finset.mem_image.2 ⟨C,Finset.mem_univ _,e⟩⟩

open scoped BigOperators
namespace SparseSupportCircuit

/-- Wires immediately read by a gate. -/
def gateRefs {w : ℕ} : Gate w → Finset (Fin w)
  | .const _ => ∅
  | .wire i | .neg i => {i}
  | .and i j | .or i j => {i,j}

private theorem refs_card {w : ℕ} (g : Gate w) : (gateRefs g).card ≤ 2 := by
  cases g <;> simp [gateRefs]
  all_goals exact (Finset.card_insert_le _ _).trans (by simp)

/-- Count direct references once; wires to gates are allowed, which only
makes this bound on the number of essential inputs coarser. -/
def usedWires {m s : ℕ} (C : CircuitCode m s) : Finset (Fin (m+s)) :=
  insert C.2 (Finset.univ.biUnion fun i : Fin s => gateRefs (C.1 i))

private theorem usedWires_card {m s : ℕ} (C : CircuitCode m s) : (usedWires C).card≤2*s+1 := by
  unfold usedWires
  have H : (Finset.univ.biUnion fun i : Fin s => gateRefs (C.1 i)).card ≤ 2*s := by
    apply Finset.card_biUnion_le.trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin s)))
      (f:=fun i=>(gateRefs (C.1 i)).card) (g:=fun _=>2) (fun i _ => refs_card (C.1 i))
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right H 1)

private theorem read_agree {m s : ℕ} (C : CircuitCode m s) (x y : Input m)
    (H : ∀ i : Fin m, i.castLE (Nat.le_add_right m s)∈usedWires C → x i=y i)
    (z : List Bool) (i : Fin (m+s)) (hi : i∈usedWires C) :
    readWire x z i=readWire y z i := by
  unfold readWire
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_ofFn]
  by_cases h : i.val<m
  · simp only [if_pos h,List.getElem?_ofFn,dif_pos h,Option.getD_some]
    exact H ⟨i.val,h⟩ (by simpa only [show Fin.castLE (Nat.le_add_right m s) ⟨i.val,h⟩=i from Fin.ext rfl] using hi)
  · simp only [if_neg h]

private theorem gate_agree {m s : ℕ} (x y : Input m) (z : List Bool) (g : Gate (m+s))
    (H : ∀ i∈gateRefs g, readWire x z i=readWire y z i) : evalGate x z g=evalGate y z g := by
  cases g with
  | const b => rfl
  | wire i => exact H i (by simp [gateRefs])
  | neg i => simp only [evalGate,H i (by simp [gateRefs])]
  | and i j => simp only [evalGate,H i (by simp [gateRefs]),H j (by simp [gateRefs])]
  | or i j => simp only [evalGate,H i (by simp [gateRefs]),H j (by simp [gateRefs])]

private theorem eval_agree {m s : ℕ} (C : CircuitCode m s) (x y : Input m)
    (H : ∀ i : Fin m, i.castLE (Nat.le_add_right m s)∈usedWires C → x i=y i) :
    evalCircuit C x=evalCircuit C y := by
  have go (l : List (Gate (m+s))) (h : ∀ g∈l,gateRefs g⊆usedWires C) (z : List Bool) :
      l.foldl (fun p g=>p++[evalGate x p g]) z=l.foldl (fun p g=>p++[evalGate y p g]) z := by
    induction l generalizing z with
    | nil => rfl
    | cons g l ih =>
      have E := gate_agree x y z g (fun i hi=>read_agree C x y H z i (h g (by simp) hi))
      simp only [List.foldl_cons,E]
      exact ih (fun g hg=>h g (List.mem_cons_of_mem _ hg)) _
  have run : runGates x C.1=runGates y C.1 := by
    apply go (List.ofFn C.1) _ []
    intro g hg i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.1 hg
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j,Finset.mem_univ _,hi⟩)
  change readWire x (runGates x C.1) C.2=readWire y (runGates y C.1) C.2
  rw [run]
  exact read_agree C x y H _ C.2 (Finset.mem_insert_self _ _)

def zeroInput (m : ℕ) : Input m := fun _=>false
def unitInput {m : ℕ} (j : Fin m) : Input m := fun i=>decide (i=j)

private theorem zero_ne_unit {m : ℕ} (j : Fin m) : zeroInput m≠unitInput j := by
  intro h
  have H := congrFun h j
  simpa [zeroInput,unitInput] using H

private theorem unit_inj (m : ℕ) : Function.Injective (@unitInput m) := by
  intro i j h
  have H := congrFun h i
  simpa [unitInput] using H.symm

private theorem all_inputs_required {m s : ℕ} (C : CircuitCode m s)
    (zero : zeroInput m∈accepted C) (units : ∀ i, unitInput i∉accepted C) : m≤2*s+1 := by
  have E (i : Fin m) : i.castLE (Nat.le_add_right m s)∈usedWires C := by
    by_contra N
    have H := eval_agree C (zeroInput m) (unitInput i) (fun j hj => by
      have h : j≠i := fun eq => N (eq ▸ hj)
      simp [unitInput,zeroInput,h])
    apply units i
    exact (accepted_iff m s C _).2 (H ▸ (accepted_iff m s C _).1 zero)
  have bound : m≤(usedWires C).card := by
    have sub : (Finset.univ.image (Fin.castLE (Nat.le_add_right m s))) ⊆ usedWires C := by
      intro j h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 h
      exact E i
    simpa [Finset.card_image_of_injective _ (Fin.castLE_injective _)] using Finset.card_le_card sub
  exact bound.trans (usedWires_card C)

/-- A support containing zero and excluding every Hamming unit uses every
input. Such a K-point support exists whenever there is room to exclude the
m units. All sizes, including circuits with zero slots, are covered. -/
theorem linear_sparse_obstruction {m K : ℕ} (kp : 0<K) (cap : m+K≤2^m) :
    ∃ S : Finset (Input m), S.card=K ∧ ∀ s (C : CircuitCode m s), accepted C=S → m≤2*s+1 := by
  classical
  let units := Finset.univ.image (@unitInput m)
  let keptOut := insert (zeroInput m) units
  let free := Finset.univ \ keptOut
  have zero : zeroInput m∉units := by
    intro e
    obtain ⟨j,_,h⟩ := Finset.mem_image.1 e
    exact zero_ne_unit j h.symm
  have blocked : keptOut.card=m+1 := by
    simp [keptOut,Finset.card_insert_of_notMem zero,units,Finset.card_image_of_injective _ (unit_inj m)]
  have card : free.card+(m+1)=2^m := by
    have H := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keptOut)
    simpa [free,blocked,Input,Fintype.card_fun] using H
  obtain ⟨rest,sub,sz⟩ := Finset.exists_subset_card_eq (s:=free) (n:=K-1) (by omega)
  refine ⟨insert (zeroInput m) rest,?_,?_⟩
  · have ne : zeroInput m∉rest := fun h => (Finset.mem_sdiff.1 (sub h)).2 (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem ne,sz]
    omega
  · intro s C Cok
    apply all_inputs_required C
    · rw [Cok]; exact Finset.mem_insert_self _ _
    · intro i hi
      rw [Cok] at hi
      rcases Finset.mem_insert.1 hi with H | H
      · exact zero_ne_unit i H.symm
      · exact (Finset.mem_sdiff.1 (sub H)).2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

end SparseSupportCircuit

namespace SparseSupportCircuit

private theorem pow_ge_succ (a : ℕ) : a+1≤2^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    omega

private theorem room_for_units {m K : ℕ} (mp : 2≤m) (sparse : K^2≤2^m) :
    m+K≤2^m := by
  have H := pow_ge_succ (m-1)
  have M : m≤2^(m-1) := by omega
  have pow : 2^m=2^(m-1)*2 := by
    conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
  have K' : K≤2^(m-1) := by
    by_cases small : K≤1
    · have P : 0<2^(m-1) := Nat.two_pow_pos _
      omega
    · have E : K*2≤K*K := Nat.mul_le_mul_left _ (by omega)
      rw [pow_two,pow] at sparse
      omega
  rw [pow]
  omega

/-- With the actual fan-in-two DAG model, for all m≥2 and 1≤K≤√(2^m),
there is a K-point support requiring strictly more than a constant fraction
of `m + m*K/(1+log₂(m+K))` gate slots. -/
theorem uniform_sparse_lower {m K : ℕ} (mp : 2≤m) (kp : 0<K) (sparse : K^2≤2^m) :
    ∃ S : Finset (Input m), S.card=K ∧ ∀ t≤sparseScale m K/128,
      ∀ C : CircuitCode m t, accepted C≠S := by
  let l := (m+K).log2+1
  let q := m*K/l
  let s := (m+q)/128
  change ∃ S : Finset (Input m), S.card=K ∧ ∀ t≤s,
      ∀ C : CircuitCode m t, accepted C≠S
  have Q : 128*s≤m+q := by
    dsimp [s]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (m+q) 128
  by_cases linear : 2*s+1<m
  · obtain ⟨S,sub,hS⟩ := linear_sparse_obstruction kp (room_for_units mp sparse)
    exact ⟨S,sub,fun t ht C e => (not_le_of_gt (by omega : 2*t+1<m)) (hS t C e)⟩
  have gap1 : 4*(7*s+4)≤q := by omega
  have core : q*l≤m*K := Nat.div_mul_le_self _ _
  have gap2 : 4*((7*s+4)*l)≤m*K := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ gap1).trans core
  have side : m*K≤3*((m/2)*K) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have pos : 0<(m/2)*K := Nat.mul_pos (by omega) kp
  have gap : (7*s+4)*l<(m/2)*K := by omega
  exact quantitative_sparse_obstruction (by omega) kp sparse gap

end SparseSupportCircuit

namespace SparseSupportCircuit

abbrev GateList (m s : ℕ) := Fin s → Gate (m+s)

def wireValue {m s : ℕ} (g : GateList m s) (i : Fin (m+s)) : Table m :=
  fun x => evalCircuit (g,i) x

def liftGate {s t : ℕ} (h : s≤t) : Gate s → Gate t
  | .const b => .const b
  | .wire i => .wire (Fin.castLE h i)
  | .neg i => .neg (Fin.castLE h i)
  | .and i j => .and (Fin.castLE h i) (Fin.castLE h j)
  | .or i j => .or (Fin.castLE h i) (Fin.castLE h j)

def appendGate {m s : ℕ} (g : GateList m s) (n : Gate (m+s)) : GateList m (s+1) :=
  Fin.snoc (fun i => liftGate (by omega) (g i)) (liftGate (by omega) n)

private theorem lift_eval {m s t : ℕ} (h : m+s≤m+t) (x : Input m) (vs : List Bool) (n : Gate (m+s)) :
    evalGate x vs (liftGate h n)=evalGate x vs n := by
  cases n <;> rfl

private theorem step_list {m s : ℕ} (x : Input m) (g : GateList m s) (n : Gate (m+s)) :
    runGates x (appendGate g n)=runGates x g ++ [evalGate x (runGates x g) n] := by
  unfold appendGate runGates
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.foldl_append,List.foldl_cons,List.foldl_nil,lift_eval]
  have E : (List.ofFn fun i : Fin s => liftGate (by omega : m+s≤m+(s+1)) (g i)) =
      (List.ofFn g).map (liftGate (by omega)) := by
    simp only [List.map_ofFn, Function.comp_def]
  simp only [E,List.foldl_map,lift_eval]

private theorem value_count {m s : ℕ} (x : Input m) (g : GateList m s) :
    (runGates x g).length=s := by
  have H (l : List (Gate (m+s))) (vs : List Bool) :
      (l.foldl (fun prior gate => prior ++ [evalGate x prior gate]) vs).length=vs.length+l.length := by
    induction l generalizing vs with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons,ih,List.length_append,List.length_singleton,List.length_cons]
      omega
  unfold runGates
  simp [H]

private theorem wired {m s : ℕ} (g : GateList m s) (i : Fin (m+s)) (x : Input m) :
    wireValue g i x=readWire (s:=s) x (runGates x g) i := rfl

/-- Appending a gate neither recomputes nor alters any old wire. -/
theorem old_wire_after_append {m s : ℕ} (g : GateList m s) (n : Gate (m+s)) (i : Fin (m+s)) :
    wireValue (appendGate g n) (Fin.castLE (by omega) i)=wireValue g i := by
  funext x
  simp only [wired,readWire,step_list,Fin.val_castLE,←List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left]
  simpa [value_count] using i.isLt

/-- The new wire alone evaluates the added operation. -/
theorem appended_wire {m s : ℕ} (g : GateList m s) (n : Gate (m+s)) :
    wireValue (appendGate g n) (Fin.last (m+s)) = fun x => evalGate x (runGates x g) n := by
  funext x
  simp only [wired,readWire,step_list,Fin.val_last,←List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right]
  · simp [value_count]
  · simp [value_count]

/-- A gate list made by extending a prefix. The property is usefully phrased
in signal semantics, so subsequent extensions may reuse intermediate gates. -/
def preserves {m s t : ℕ} (g : GateList m s) (n : GateList m t) : Prop :=
  ∀ i : Fin (m+s), ∃ j : Fin (m+t), wireValue n j=wireValue g i

theorem preserves_refl {m s : ℕ} (g : GateList m s) : preserves g g := fun i => ⟨i,rfl⟩

theorem preserves_trans {m s t u : ℕ} {a : GateList m s} {b : GateList m t} {c : GateList m u}
    (h : preserves a b) (k : preserves b c) : preserves a c := by
  intro i
  obtain ⟨j,J⟩ := h i
  obtain ⟨v,V⟩ := k j
  exact ⟨v,V.trans J⟩

theorem append_preserves {m s : ℕ} (g : GateList m s) (n : Gate (m+s)) : preserves g (appendGate g n) :=
  fun i => ⟨_, old_wire_after_append g n i⟩

def available {m s : ℕ} (g : GateList m s) (f : Table m) : Prop :=
  ∃ i : Fin (m+s), wireValue g i=f

theorem available_of_preserves {m s t : ℕ} {g : GateList m s} {n : GateList m t} {f : Table m}
    (h : preserves g n) (p : available g f) : available n f := by
  obtain ⟨i,I⟩ := p
  obtain ⟨j,J⟩ := h i
  exact ⟨j,J.trans I⟩

theorem input_available {m s : ℕ} (g : GateList m s) (i : Fin m) : available g (fun x=>x i) := by
  refine ⟨Fin.castLE (by omega) i,?_⟩
  funext x
  simp only [wired,readWire,Fin.val_castLE,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp)]
  simp

theorem append_const_available {m s : ℕ} (g : GateList m s) (b : Bool) :
    available (appendGate g (.const b)) (fun _=>b) := ⟨_, appended_wire g (.const b)⟩

theorem append_neg_available {m s : ℕ} (g : GateList m s) {f : Table m} {i : Fin (m+s)}
    (h : wireValue g i=f) : available (appendGate g (.neg i)) (fun x=>!(f x)) := by
  refine ⟨_,(appended_wire g (.neg i)).trans ?_⟩
  subst f
  rfl

theorem append_and_available {m s : ℕ} (g : GateList m s) {f p : Table m} {i j : Fin (m+s)}
    (h : wireValue g i=f) (k : wireValue g j=p) :
      available (appendGate g (.and i j)) (fun x=>f x && p x) := by
  refine ⟨_,(appended_wire g (.and i j)).trans ?_⟩
  subst f
  subst p
  rfl

theorem append_or_available {m s : ℕ} (g : GateList m s) {f p : Table m} {i j : Fin (m+s)}
    (h : wireValue g i=f) (k : wireValue g j=p) :
      available (appendGate g (.or i j)) (fun x=>f x || p x) := by
  refine ⟨_,(appended_wire g (.or i j)).trans ?_⟩
  subst f
  subst p
  rfl

end SparseSupportCircuit

open scoped BigOperators

namespace SparseSupportCircuit

/-- Add at most `budget` slots while preserving every old signal and
providing the listed semantic outputs. -/
def canAdd {m s : ℕ} (g : GateList m s) (budget : ℕ) (outputs : Set (Table m)) : Prop :=
  ∃ t : ℕ, ∃ h : GateList m t, t≤s+budget ∧ preserves g h ∧ ∀ f∈outputs, available h f

private theorem add_many {m s : ℕ} (g : GateList m s) {I : Type}
    (rows : Finset I) (cost : I→ℕ) (outputs : I→Set (Table m))
    (step : ∀ i∈rows, ∀ t (h : GateList m t), preserves g h → canAdd h (cost i) (outputs i)) :
    canAdd g (∑ i∈rows, cost i) {f | ∃ i∈rows, f∈outputs i} := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
    refine ⟨s,g,by simp,preserves_refl g,?_⟩
    simp
  | @insert i rows fresh ih =>
    obtain ⟨t,h,th,ph,haves⟩ := ih (fun v vh => step v (Finset.mem_insert_of_mem vh))
    obtain ⟨u,k,uk,pk,present⟩ := step i (Finset.mem_insert_self _ _) t h ph
    refine ⟨u,k,?_,preserves_trans ph pk,?_⟩
    · rw [Finset.sum_insert fresh]; omega
    · intro f H
      obtain ⟨v,vr,vo⟩ := H
      rcases Finset.mem_insert.1 vr with Q | Q
      · subst v
        exact present f vo
      · exact available_of_preserves pk (haves f ⟨v,Q,vo⟩)

private theorem add_singletons {m s : ℕ} (g : GateList m s) {I : Type}
    (rows : Finset I) (cost : ℕ) (out : I→Table m)
    (step : ∀ i∈rows, ∀ t (h : GateList m t), preserves g h → canAdd h cost {out i}) :
    canAdd g (rows.card*cost) {f | ∃ i∈rows, f=out i} := by
  simpa using add_many g rows (fun _=>cost) (fun i=>{out i}) step

private abbrev negated {m : ℕ} (i : Fin m) : Table m := fun x=> !(x i)
private def literal {m : ℕ} (i : Fin m) (b : Bool) : Table m := fun x=>x i == b

private theorem literal_available {m s : ℕ} (g : GateList m s)
    (n : ∀ i, available g (negated i)) (i : Fin m) (b : Bool) : available g (literal i b) := by
  cases b
  · convert n i using 1
    funext x
    cases hx : x i <;> simp [literal,negated,hx]
  · convert input_available g i using 1
    funext x
    cases hx : x i <;> simp [literal,hx]

private theorem add_negations {m s : ℕ} (g : GateList m s) :
    canAdd g m {f | ∃ i : Fin m, f=negated i} := by
  have H := add_singletons g (Finset.univ : Finset (Fin m)) 1 negated
    (fun i _ _ h _ => by
      obtain ⟨w,W⟩ := input_available h i
      refine ⟨_,appendGate h (.neg w),le_rfl,append_preserves h _,?_⟩
      intro f e
      rw [Set.mem_singleton_iff.1 e]
      exact append_neg_available h W)
  simpa using H

def allFlags {m : ℕ} {I : Type} (rows : Finset I) (f : I→Table m) : Table m :=
  fun x=> decide (∀ i∈rows, f i x=true)

def anyFlags {m : ℕ} {I : Type} (rows : Finset I) (f : I→Table m) : Table m :=
  fun x=> decide (∃ i∈rows, f i x=true)

private theorem allFlags_insert {m : ℕ} {I : Type} [DecidableEq I] (rows : Finset I)
    (i : I) (f : I→Table m) : allFlags (insert i rows) f = fun x=> f i x && allFlags rows f x := by
  funext x
  rw [Bool.eq_iff_iff]
  simp [allFlags,Finset.forall_mem_insert]

private theorem anyFlags_insert {m : ℕ} {I : Type} [DecidableEq I] (rows : Finset I)
    (i : I) (f : I→Table m) : anyFlags (insert i rows) f = fun x=> f i x || anyFlags rows f x := by
  funext x
  rw [Bool.eq_iff_iff]
  simp [anyFlags,Finset.exists_mem_insert]

/-- Fold conjunction over already available signals, using at most one gate
per input signal (the neutral constant is shared). -/
theorem add_all_flags {m s : ℕ} (g : GateList m s) {I : Type} (rows : Finset I)
    (f : I→Table m) (T : available g (fun _=>true)) (H : ∀ i∈rows, available g (f i)) :
    canAdd g rows.card {allFlags rows f} := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
    refine ⟨_,g,by simp,preserves_refl _,?_⟩
    intro h e
    rw [Set.mem_singleton_iff.1 e]
    have E : allFlags ∅ f = fun _=>true := by funext x; simp [allFlags]
    rw [E]
    exact T
  | @insert i rows fresh ih =>
    have inRows (j : I) (hj : j∈rows) := H j (Finset.mem_insert_of_mem hj)
    obtain ⟨t,k,B,P,A⟩ := ih inRows
    obtain ⟨l,L⟩ := available_of_preserves P (H i (Finset.mem_insert_self i rows))
    obtain ⟨r,R⟩ := A (allFlags rows f) (by simp)
    refine ⟨t+1,appendGate k (.and l r),?_,preserves_trans P (append_preserves k _),?_⟩
    · rw [Finset.card_insert_of_notMem fresh]; omega
    · intro h e
      rw [Set.mem_singleton_iff.1 e,allFlags_insert]
      exact append_and_available k L R

/-- Fold disjunction over already available signals, using at most one gate
per input signal. -/
theorem add_any_flags {m s : ℕ} (g : GateList m s) {I : Type} (rows : Finset I)
    (f : I→Table m) (F : available g (fun _=>false)) (H : ∀ i∈rows, available g (f i)) :
    canAdd g rows.card {anyFlags rows f} := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
    refine ⟨_,g,by simp,preserves_refl _,?_⟩
    intro h e
    rw [Set.mem_singleton_iff.1 e]
    have E : anyFlags ∅ f = fun _=>false := by funext x; simp [anyFlags]
    rw [E]
    exact F
  | @insert i rows fresh ih =>
    have inRows (j : I) (hj : j∈rows) := H j (Finset.mem_insert_of_mem hj)
    obtain ⟨t,k,B,P,A⟩ := ih inRows
    obtain ⟨l,L⟩ := available_of_preserves P (H i (Finset.mem_insert_self i rows))
    obtain ⟨r,R⟩ := A (anyFlags rows f) (by simp)
    refine ⟨t+1,appendGate k (.or l r),?_,preserves_trans P (append_preserves k _),?_⟩
    · rw [Finset.card_insert_of_notMem fresh]; omega
    · intro h e
      rw [Set.mem_singleton_iff.1 e,anyFlags_insert]
      exact append_or_available k L R

private def matchRow {m : ℕ} (v : Input m) : Table m := fun x=> decide (x=v)

private theorem matchRow_as_conjunction {m : ℕ} (v : Input m) :
    matchRow v=allFlags (Finset.univ : Finset (Fin m)) (fun i=>literal i (v i)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp [matchRow,allFlags,literal,funext_iff]

private theorem accept_rows {m : ℕ} (rows : Finset (Input m)) :
    anyFlags rows matchRow=fun x=> decide (x∈rows) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp [anyFlags,matchRow,eq_comm]

private theorem initialize_signals (m : ℕ) :
    ∃ s : ℕ, ∃ g : GateList m s, s≤2+m ∧ available g (fun _=>true) ∧
      available g (fun _=>false) ∧ ∀ i, available g (negated i) := by
  let empty : GateList m 0 := Fin.elim0
  let constants := appendGate (appendGate empty (.const false)) (.const true)
  have T := append_const_available (appendGate empty (.const false)) true
  have F := available_of_preserves (append_preserves (appendGate empty (.const false)) (.const true))
    (append_const_available empty false)
  change available constants (fun _=>true) at T
  change available constants (fun _=>false) at F
  obtain ⟨s,g,B,P,N⟩ := add_negations constants
  exact ⟨s,g,B,available_of_preserves P T,available_of_preserves P F,fun i=>N _ ⟨i,rfl⟩⟩

/-- The elementary DNF upper bound in the same gate model as the lower
bound. Negated inputs and constants are shared across all rows. -/
theorem explicit_support_dnf {m : ℕ} (rows : Finset (Input m)) :
    ∃ s ≤ (m+1)*rows.card+m+2, ∃ C : CircuitCode m s, accepted C=rows := by
  obtain ⟨s,g,B,TF,FF,aux⟩ := initialize_signals m
  have many := add_singletons g rows m matchRow (fun v _ _ h p=> by
    rw [matchRow_as_conjunction]
    simpa using add_all_flags h (Finset.univ : Finset (Fin m)) (fun i=>literal i (v i))
      (available_of_preserves p TF) (fun i _ =>literal_available h (fun j=>available_of_preserves p (aux j)) i (v i)))
  obtain ⟨t,h,D,R,M⟩ := many
  obtain ⟨u,k,E,_,O⟩ := add_any_flags h rows matchRow (available_of_preserves R FF)
    (fun i hi=>M _ ⟨i,hi,rfl⟩)
  obtain ⟨out,eq⟩ := O (anyFlags rows matchRow) (by simp)
  refine ⟨u,?_,(k,out),?_⟩
  · calc
      _ ≤ (2+m)+rows.card*m+rows.card := by
        omega
      _ = _ := by ring
  · ext x
    simp only [accepted,Finset.mem_filter,Finset.mem_univ,true_and]
    change (wireValue k out x=true) ↔ x∈rows
    rw [eq,accept_rows]
    simp

end SparseSupportCircuit

open scoped BigOperators

namespace SparseSupportCircuit

private theorem finite_blocks {A : Type} (S : Finset A) {b : ℕ} (bp : 0<b) :
    ∃ blocks : Fin (S.card/b+1)→Finset A,
      (∀ a, a∈S ↔ ∃ i, a∈blocks i) ∧ ∀ i, (blocks i).card≤b := by
  classical
  let label : ↥S→Fin (S.card/b+1) := fun a =>
    ⟨(S.equivFin a).val/b, by
      have H := Nat.div_le_div_right (c:=b) (S.equivFin a).isLt.le
      omega⟩
  let sub (i) := (Finset.univ : Finset ↥S).filter fun a => label a=i
  refine ⟨fun i=> (sub i).image Subtype.val,?_,?_⟩
  · intro a
    constructor
    · intro m
      refine ⟨label ⟨a,m⟩,Finset.mem_image.2 ⟨⟨a,m⟩,?_,rfl⟩⟩
      simp [sub]
    · rintro ⟨i,h⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 h
      exact v.2
  · intro i
    have be : (sub i).card≤b := by
      rw [←Fintype.card_coe (sub i),←Fintype.card_fin b]
      let f (a : ↥(sub i)) : Fin b := ⟨(S.equivFin a.val).val%b,Nat.mod_lt _ bp⟩
      apply Fintype.card_le_of_injective f
      intro u v E
      have R := congrArg Fin.val E
      change (S.equivFin u.val).val%b=(S.equivFin v.val).val%b at R
      have D (a : ↥(sub i)) : (S.equivFin a.val).val/b=i.val := by
        have H := (Finset.mem_filter.1 a.2).2
        exact congrArg Fin.val H
      apply Subtype.ext
      apply S.equivFin.injective
      apply Fin.ext
      calc
        _ = b*((S.equivFin u.val).val/b)+(S.equivFin u.val).val%b := (Nat.div_add_mod _ _).symm
        _ = b*((S.equivFin v.val).val/b)+(S.equivFin v.val).val%b := by rw [D u,D v,R]
        _ = _ := Nat.div_add_mod _ _
    exact Finset.card_image_le.trans be

private abbrev ColumnPat {m : ℕ} (rows : Finset (Input m)) := ↥rows → Bool

private def columnPattern {m : ℕ} (rows : Finset (Input m)) (i : Fin m) : ColumnPat rows :=
  fun r => r.val i

private def columnGroup {m : ℕ} (rows : Finset (Input m)) (p : ColumnPat rows) : Finset (Fin m) :=
  Finset.univ.filter fun i=>columnPattern rows i=p

private def groupFlag {m : ℕ} (rows : Finset (Input m)) (p : ColumnPat rows) (b : Bool) : Table m :=
  allFlags (columnGroup rows p) (fun i=>literal i b)

private theorem column_cost {m : ℕ} (rows : Finset (Input m)) :
    (∑ a : ColumnPat rows × Bool, (columnGroup rows a.1).card)=2*m := by
  rw [Fintype.sum_prod_type]
  have fib : (∑ p : ColumnPat rows, (columnGroup rows p).card)=m := by
    simpa [columnGroup] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (ColumnPat rows)) (columnPattern rows)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,two_mul,
    Finset.sum_add_distrib,fib]

private theorem pattern_count {m : ℕ} (rows : Finset (Input m)) : Fintype.card (ColumnPat rows)=2^rows.card :=
  by simp [ColumnPat, Fintype.card_fun]

private theorem row_by_column_flags {m : ℕ} (rows : Finset (Input m)) (r : ↥rows) :
    matchRow r.val = allFlags (Finset.univ : Finset (ColumnPat rows)) (fun p=>groupFlag rows p (p r)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [matchRow,allFlags,decide_eq_true_eq,Finset.mem_univ,true_implies]
  change x=r.val ↔ ∀ p, allFlags (columnGroup rows p) (fun i=>literal i (p r)) x=true
  constructor
  · rintro rfl p
    simp only [allFlags,decide_eq_true_eq,literal,beq_iff_eq,columnGroup,Finset.mem_filter,Finset.mem_univ,true_and]
    intro i hi
    exact congrFun hi r
  · intro H
    funext i
    have E := H (columnPattern rows i)
    simp only [allFlags,decide_eq_true_eq,literal,beq_iff_eq] at E
    exact E i (by simp [columnGroup])

private theorem batch_cost {m s : ℕ} (g : GateList m s) (rows : Finset (Input m))
    (T : available g (fun _=>true)) (F : available g (fun _=>false))
    (N : ∀ i, available g (negated i)) :
    canAdd g (2*m+rows.card*2^rows.card+rows.card) {anyFlags rows matchRow} := by
  classical
  let flags (a : ColumnPat rows×Bool) : Set (Table m) := {groupFlag rows a.1 a.2}
  obtain ⟨t,k,K,P,flag⟩ := add_many g (Finset.univ : Finset (ColumnPat rows×Bool))
    (fun a => (columnGroup rows a.1).card) flags
    (fun a _ _ h hp=> add_all_flags h (columnGroup rows a.1) (fun i=>literal i a.2)
        (available_of_preserves hp T) (fun i _=>literal_available h (fun j=>available_of_preserves hp (N j)) i a.2))
  rw [column_cost] at K
  obtain ⟨u,h,U,D,A⟩ := add_singletons k (Finset.univ : Finset ↥rows) (2^rows.card)
    (fun r=>matchRow r.val) (fun r _ _ n p=> by
      rw [row_by_column_flags]
      have C := add_all_flags n (Finset.univ : Finset (ColumnPat rows)) (fun p=>groupFlag rows p (p r))
        (available_of_preserves p (available_of_preserves P T))
        (fun b _=>available_of_preserves p (flag _ ⟨(b,b r),Finset.mem_univ _,Set.mem_singleton _⟩))
      simpa [pattern_count] using C)
  simp only [Finset.card_univ,Fintype.card_coe] at U
  obtain ⟨v,y,V,Q,M⟩ := add_any_flags h rows matchRow (available_of_preserves (preserves_trans P D) F)
    (fun r hr=>A _ ⟨⟨r,hr⟩,Finset.mem_univ _,rfl⟩)
  exact ⟨v,y,by omega,preserves_trans P (preserves_trans D Q),M⟩

private theorem union_flags {m : ℕ} {A : Type} [Fintype A]
    {rows : Finset (Input m)} (buckets : A→Finset (Input m))
    (cover : ∀ x, x∈rows ↔ ∃ i, x∈buckets i) :
    anyFlags (Finset.univ : Finset A) (fun i=>anyFlags (buckets i) matchRow) = fun x=>decide (x∈rows) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp [anyFlags,matchRow,cover,eq_comm]

/-- Group arbitrary support rows in batches of at most `b`. Within each batch
all columns with the same bit pattern share both of their conjunction flags. -/
theorem explicit_support_row_batches {m b : ℕ} (rows : Finset (Input m)) (bp : 0<b) :
    ∃ s≤m+2+(rows.card/b+1)*(2*m+b*2^b+b+1), ∃ C : CircuitCode m s, accepted C=rows := by
  classical
  obtain ⟨buckets,cover,cap⟩ := finite_blocks rows bp
  obtain ⟨s,g,S,T,F,N⟩ := initialize_signals m
  obtain ⟨t,h,H,P,A⟩ := add_singletons g Finset.univ (2*m+b*2^b+b)
    (fun i=>anyFlags (buckets i) matchRow) (fun i _ _ k p=>by
      obtain ⟨u,y,U,Q,M⟩ := batch_cost k (buckets i) (available_of_preserves p T)
        (available_of_preserves p F) (fun j=>available_of_preserves p (N j))
      refine ⟨u,y,?_,Q,M⟩
      have LE : (buckets i).card*2^(buckets i).card≤b*2^b :=
        Nat.mul_le_mul (cap i) (Nat.pow_le_pow_right (by decide) (cap i))
      have C := cap i
      omega)
  obtain ⟨u,k,K,_,O⟩ := add_any_flags h Finset.univ (fun i=>anyFlags (buckets i) matchRow)
    (available_of_preserves P F) (fun i hi=>A _ ⟨i,hi,rfl⟩)
  have V : anyFlags Finset.univ (fun i=>anyFlags (buckets i) matchRow)∈
      ({anyFlags Finset.univ (fun i=>anyFlags (buckets i) matchRow)} : Set (Table m)) := by simp
  obtain ⟨out,E⟩ := O _ V
  refine ⟨u,?_,(k,out),?_⟩
  · simp only [Finset.card_univ,Fintype.card_fin] at H K
    calc
      _ ≤ (2+m)+(rows.card/b+1)*(2*m+b*2^b+b)+(rows.card/b+1) := by omega
      _ = _ := by ring
  · ext x
    simp only [accepted,Finset.mem_filter,Finset.mem_univ,true_and]
    change (wireValue k out x=true) ↔ x∈rows
    rw [E,union_flags buckets cover]
    simp

end SparseSupportCircuit

open scoped BigOperators

namespace SparseSupportCircuit

private abbrev BlockWords {m : ℕ} (I : Finset (Fin m)) := ↥I→Bool

private def matchesBlock {m : ℕ} (I : Finset (Fin m)) (p : BlockWords I) : Table m :=
  fun x=>decide (∀ i : ↥I, x i=p i)

private theorem word_card {m : ℕ} (I : Finset (Fin m)) :
    Fintype.card (BlockWords I)=2^I.card := by simp

private def restrictWord {m : ℕ} {I : Finset (Fin m)} {i : Fin m}
    (p : BlockWords (insert i I)) : BlockWords I :=
  fun j=>p ⟨j,Finset.mem_insert_of_mem j.2⟩

private theorem block_insert {m : ℕ} (I : Finset (Fin m)) (i : Fin m)
    (p : BlockWords (insert i I)) :
    matchesBlock (insert i I) p = fun x=>
      matchesBlock I (restrictWord p) x && literal i (p ⟨i,Finset.mem_insert_self _ _⟩) x := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,matchesBlock,literal,decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro E
    exact ⟨fun j=>E ⟨j,Finset.mem_insert_of_mem j.2⟩,E ⟨i,Finset.mem_insert_self _ _⟩⟩
  · rintro ⟨later,atI⟩ ⟨j,hj⟩
    rcases Finset.mem_insert.1 hj with h|h
    · subst j
      exact atI
    · exact later ⟨j,h⟩

/-- Compute the entire block indicator table once by extending each
prefix indicator with the one available literal corresponding to that row. -/
private theorem prefix_table {m s : ℕ} (g : GateList m s) (I : Finset (Fin m))
    (T : available g (fun _=>true)) (N : ∀ i,available g (negated i)) :
    canAdd g (2^(I.card+1)-2) {f | ∃ p,f=matchesBlock I p} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨s,g,by simp,preserves_refl _,?_⟩
    rintro f ⟨p,rfl⟩
    have E : matchesBlock ∅ p=fun _=>true := by funext x; simp [matchesBlock]
    rw [E]
    exact T
  | @insert i I fresh ih =>
    obtain ⟨t,h,H,P,A⟩ := ih
    obtain ⟨u,k,K,Q,B⟩ := add_singletons h (Finset.univ : Finset (BlockWords (insert i I))) 1
      (matchesBlock (insert i I)) (fun p _ _ n r => by
        obtain ⟨j,J⟩ := available_of_preserves r (A _ ⟨restrictWord p,rfl⟩)
        obtain ⟨l,L⟩ := literal_available n (fun v=>available_of_preserves (preserves_trans P r) (N v))
          i (p ⟨i,Finset.mem_insert_self _ _⟩)
        refine ⟨_,appendGate n (.and j l),le_rfl,append_preserves n _,?_⟩
        intro f e
        rw [Set.mem_singleton_iff.1 e,block_insert]
        exact append_and_available n J L)
    rw [Finset.card_univ,word_card,Finset.card_insert_of_notMem fresh,Nat.mul_one] at K
    refine ⟨u,k,?_,preserves_trans P Q,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,pow_succ]
      have pos : 2≤(2:ℕ)^(I.card+1) := by rw [pow_succ]; have P := Nat.two_pow_pos I.card; omega
      omega
    · rintro f ⟨p,rfl⟩
      exact B _ ⟨p,Finset.mem_univ _,rfl⟩

private theorem row_by_blocks {m : ℕ} {Z : Type} [Fintype Z]
    (blocks : Z→Finset (Fin m)) (cover : ∀ j, ∃ i,j∈blocks i) (r : Input m) :
    matchRow r=allFlags (Finset.univ : Finset Z)
      (fun i=>matchesBlock (blocks i) (fun j=>r j)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [matchRow,allFlags,matchesBlock,decide_eq_true_eq,Finset.mem_univ,true_implies]
  constructor
  · rintro rfl _ _
    rfl
  · intro H
    funext j
    obtain ⟨i,J⟩ := cover j
    exact H i ⟨j,J⟩

/-- Divide the variables into blocks of width at most `b`. Each accepting
row uses only one already computed indicator per block, plus an output OR. -/
theorem explicit_support_variable_blocks {m b : ℕ} (rows : Finset (Input m)) (bp : 0<b) :
    ∃ s≤m+2+(m/b+1)*2^(b+1)+rows.card*(m/b+1)+rows.card,
      ∃ C : CircuitCode m s, accepted C=rows := by
  classical
  have E := finite_blocks (Finset.univ : Finset (Fin m)) bp
  have cardU : (Finset.univ : Finset (Fin m)).card=m := by simp
  rw [cardU] at E
  simp only [Finset.mem_univ,true_iff] at E
  obtain ⟨blocks,cover,cap⟩ := E
  obtain ⟨s,g,S,T,F,N⟩ := initialize_signals m
  let outs (i : Fin (m/b+1)) : Set (Table m) := {f|∃ p, f=matchesBlock (blocks i) p}
  obtain ⟨t,h,H,P,A⟩ := add_many g (Finset.univ : Finset (Fin (m/b+1))) (fun _=>2^(b+1)) outs
    (fun i _ _ k p=>by
      obtain ⟨u,y,U,Q,M⟩ := prefix_table k (blocks i) (available_of_preserves p T)
        (fun j=>available_of_preserves p (N j))
      have powLe : 2^((blocks i).card+1)≤2^(b+1) := Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ (cap i))
      exact ⟨u,y,U.trans (Nat.add_le_add_left ((Nat.sub_le _ _).trans powLe) _),Q,M⟩)
  obtain ⟨u,k,K,Q,R⟩ := add_singletons h rows (m/b+1) matchRow
    (fun r _ _ h' P' => by
      rw [row_by_blocks blocks cover]
      simpa using add_all_flags h' (Finset.univ : Finset (Fin (m/b+1)))
        (fun i=>matchesBlock (blocks i) (fun j=>r j)) (available_of_preserves (preserves_trans P P') T)
        (fun i _ => available_of_preserves P' (A _ ⟨i,Finset.mem_univ _,⟨_,rfl⟩⟩)))
  obtain ⟨v,y,V,_,M⟩ := add_any_flags k rows matchRow (available_of_preserves (preserves_trans P Q) F)
    (fun i hi=>R _ ⟨i,hi,rfl⟩)
  obtain ⟨out,E⟩ := M (anyFlags rows matchRow) (by simp)
  refine ⟨v,?_,(y,out),?_⟩
  · have B : (∑ _i : Fin (m/b+1), (2:ℕ)^(b+1))=(m/b+1)*2^(b+1) := by simp [nsmul_eq_mul]
    rw [B] at H
    omega
  · ext x
    simp only [accepted,Finset.mem_filter,Finset.mem_univ,true_and]
    change (wireValue y out x=true) ↔ x∈rows
    rw [E,accept_rows]
    simp

end SparseSupportCircuit

namespace SparseSupportCircuit

private theorem log_le_twice {m K : ℕ} (mp : 0<m) (h : K≤m) : (m+K).log2+1≤m.log2+2 := by
  have E : m < 2^(m.log2+1) := (Nat.log2_lt (by omega)).1 (by omega)
  have F : m+K < 2^(m.log2+2) := by rw [pow_succ]; omega
  have G : (m+K).log2 < m.log2+2 := (Nat.log2_lt (by omega)).2 F
  omega

private theorem ratio_bound {a n b L c : ℕ} (lp : 0<L) (cp : 0<c) (hb : L≤c*b) :
    a*(n/b)<c*(a*n/L+1) := by
  have D : (n/b)*b≤n := Nat.div_mul_le_self n b
  have N : a*n<(a*n/L+1)*L := (Nat.div_lt_iff_lt_mul lp).1 (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=L)
  calc
    _ ≤ (a*(n/b))*(c*b) := Nat.mul_le_mul_left _ hb
    _ = (c*a)*((n/b)*b) := by ring
    _ ≤ (c*a)*n := Nat.mul_le_mul_left _ D
    _ < _ := by
      have E := Nat.mul_lt_mul_of_pos_left N cp
      rw [show c*(a*n/L+1)*L=c*((a*n/L+1)*L) by ring]
      rwa [Nat.mul_assoc] at ⊢

/-- Uniform constructive upper bound, with explicit constants in the gate
slot model and the same integer scale used in the counting lower bound. -/
theorem uniform_sparse_upper {m : ℕ} (rows : Finset (Input m)) (mp : 0<m)
    (kp : 0<rows.card) (sparse : rows.card^2≤2^m) :
    ∃ s≤128*sparseScale m rows.card, ∃ C : CircuitCode m s, accepted C=rows := by
  let K := rows.card
  let L := (m+K).log2+1
  let q := m*K/L
  change ∃ s≤128*(m+q), ∃ C : CircuitCode m s, accepted C=rows
  have kpos : 0<K := kp
  have lpos : 0<L := by dsimp [L]; omega
  by_cases lower : K≤m
  · by_cases small : m<4
    · obtain ⟨s,S,C,E⟩ := explicit_support_dnf rows
      change s≤(m+1)*K+m+2 at S
      have H := Nat.mul_le_mul_left (m+1) lower
      have H' : (m+1)*m≤4*m := Nat.mul_le_mul_right _ (by omega)
      have J : (m+1)*K≤4*m := H.trans H'
      have A : s≤5*m+2 := by omega
      have B : 5*m+2≤128*m := by omega
      exact ⟨s,A.trans (B.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),C,E⟩
    · let b := m.log2/2
      have blo : 2≤m.log2 := (Nat.le_log2 (by omega)).2 (by omega)
      have bp : 0<b := by dsimp [b]; omega
      have b2 : b*2≤m.log2 := Nat.div_mul_le_self _ _
      have p2 : 2^(b*2)≤m := (Nat.le_log2 (by omega)).1 b2
      have bpower : b+1≤2^b := pow_ge_succ b
      have Lmb : L≤5*b := by
        have H := log_le_twice mp lower
        dsimp only [L]
        dsimp only [b] at bp ⊢
        omega
      have vsmall : b*2^b≤m := by
        calc
          _ ≤ 2^b*2^b := Nat.mul_le_mul_right _ (by omega)
          _ = 2^(b*2) := by rw [←pow_add]; congr 1; omega
          _ ≤ _ := p2
      have bsmall : b+1≤m := by
        have bpow : 2^b≤2^(b*2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact bpower.trans (bpow.trans p2)
      obtain ⟨s,S,C,E⟩ := explicit_support_row_batches rows bp
      change s≤m+2+(K/b+1)*(2*m+b*2^b+b+1) at S
      have bound : (K/b+1)*(2*m+b*2^b+b+1)≤(K/b+1)*(4*m) :=
        Nat.mul_le_mul_left _ (by omega)
      have R : m*(K/b)<5*(q+1) := ratio_bound lpos (by decide) Lmb
      have I : (K/b+1)*(4*m) = 4*(m*(K/b))+4*m := by ring
      rw [I] at bound
      exact ⟨s,by omega,C,E⟩
  · let b := K.log2
    have K2 : 2≤K := by omega
    have bp : 0<b := (Nat.le_log2 (by omega)).2 K2
    have Lkb : L≤3*b := by
      have H := log_le_twice kpos (show m≤K by omega)
      rw [Nat.add_comm K m] at H
      change L≤b+2 at H
      omega
    have p : 2^b≤K := (Nat.le_log2 (by omega)).1 le_rfl
    have bm : b≤m := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
      have E : K≤K*K := Nat.le_mul_of_pos_right K kpos
      change K^2≤2^m at sparse
      rw [pow_two] at sparse
      exact p.trans (E.trans sparse)
    have mb : 1≤m/b := (Nat.one_le_div_iff bp).2 bm
    have Kmb : K≤K*(m/b) := Nat.le_mul_of_pos_right K (by omega)
    have g : 2^(b+1)≤2*K := by rw [pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ p
    have U : (m/b+1)*2^(b+1)≤(m/b+1)*(2*K) := Nat.mul_le_mul_left _ g
    have I : (m/b+1)*(2*K)=2*(K*(m/b))+2*K := by ring
    have I' : K*(m/b+1)=K*(m/b)+K := by rw [Nat.mul_add,Nat.mul_one]
    rw [I] at U
    obtain ⟨s,S,C,E⟩ := explicit_support_variable_blocks rows bp
    change s≤m+2+(m/b+1)*2^(b+1)+K*(m/b+1)+K at S
    rw [I'] at S
    have R : K*(m/b)<3*(q+1) := by
      have J := ratio_bound (a:=K) (n:=m) lpos (by decide) Lkb
      simpa only [Nat.mul_comm K m] using J
    exact ⟨s,by omega,C,E⟩

private theorem one_input_lower : ∃ S : Finset (Input 1), S.card=1 ∧
    ∀ t≤sparseScale 1 1/128, ∀ C : CircuitCode 1 t, accepted C≠S := by
  let S : Finset (Input 1) := {fun _=>false}
  refine ⟨S,by simp [S],?_⟩
  intro t ht C
  have st : sparseScale 1 1 / 128=0 := by decide
  rw [st] at ht
  have tt : t=0 := by omega
  subst t
  have H : ∀ D : CircuitCode 1 0, accepted D≠({fun _=>false}:Finset (Input 1)) := by decide
  exact H C

end SparseSupportCircuit

open SparseSupportCircuit

/-- Worst-case bounded-fan-in circuit size of an exactly K-point Boolean
support, through the half-density-exponent range, with explicit constants. -/
theorem solution (m K : ℕ) (mp : 0<m) (kp : 0<K) (sparse : K^2≤2^m) :
    (∀ rows : Finset (Input m), rows.card=K → ∃ s≤128*sparseScale m K,
      ∃ C : CircuitCode m s, accepted C=rows) ∧
    (∃ rows : Finset (Input m), rows.card=K ∧ ∀ s≤sparseScale m K/128,
      ∀ C : CircuitCode m s, accepted C≠rows) := by
  constructor
  · intro rows H
    rw [←H] at kp sparse ⊢
    exact uniform_sparse_upper rows mp kp sparse
  · by_cases n : m=1
    · subst m
      have k : K=1 := by
        have X : K≤K*K := Nat.le_mul_of_pos_right K kp
        rw [pow_two] at sparse
        change K*K≤2 at sparse
        by_contra neq
        have H : 2≤K := by omega
        have Z : 2*2≤K*K := Nat.mul_le_mul H H
        omega
      subst K
      exact one_input_lower
    · exact uniform_sparse_lower (by omega) kp sparse
