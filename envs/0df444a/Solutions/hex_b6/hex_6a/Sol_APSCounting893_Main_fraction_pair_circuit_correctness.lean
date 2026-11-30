-- Prove2me | solution 1 for APSCounting893.Main.fraction_pair_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:34:53.587669+00:00
-- url     : https://prove2.me/submissions/d0ff6205-bdd4-4dd8-83ce-bef324c74821

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_f7.hex_6a.Def_APSCounting893_Main_FractionCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib.Data.List.Forall2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

lemma compile_fraction_gate_prefix {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    gs <+: (compileFractionGate gs pairs g).1 := by
  cases g <;> exact List.prefix_append _ _
lemma compile_fraction_gate_length {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    (compileFractionGate gs pairs g).1.length ≤ gs.length+4 := by
  cases g <;> simp [compileFractionGate] <;> omega
lemma compile_fraction_gate_division_free {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n)
    (hgs : ∀ h∈gs, match h with | .div _ _ => False | _ => True) :
    ∀ h∈(compileFractionGate gs pairs g).1,
      match h with | .div _ _ => False | _ => True := by
  cases g <;> intro h hh
  all_goals simp only [compileFractionGate,List.mem_append,List.mem_cons,List.mem_singleton] at hh
  all_goals aesop
lemma compile_fraction_gates_length {n : ℕ} (input gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) :
    (compileFractionGates input gs pairs).1.length ≤ gs.length+4*input.length := by
  induction input generalizing gs pairs with
  | nil => simp [compileFractionGates]
  | cons g input ih =>
    change (compileFractionGates input (compileFractionGate gs pairs g).1
      (pairs++[(compileFractionGate gs pairs g).2])).1.length ≤ _
    have h1 := ih (compileFractionGate gs pairs g).1 (pairs++[(compileFractionGate gs pairs g).2])
    have h2 := compile_fraction_gate_length gs pairs g
    simp only [List.length_cons]
    omega
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def gateListPolynomials (P : CoefficientPresentation) {n : ℕ}
    (gs : List (ArithmeticGate n)) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  gs.foldl (polynomialCircuitStep P) (some [])
lemma gate_list_append_value {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (g : ArithmeticGate n)
    (values : List (MvPolynomial (Fin n) P.Field)) (v : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hGate : polynomialGateValue P values g=some v) :
    gateListPolynomials P (gs++[g])=some (values++[v]) := by
  simp only [gateListPolynomials,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  rw [hRun]
  simp [polynomialCircuitStep,hGate]
lemma gate_list_append_mul {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.mul a b])=some (values++[x*y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_add {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.add a b])=some (values++[x+y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_constant {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (cs : List ℚ) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.constant cs])=some (values++[MvPolynomial.C (P.scalar cs)]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma gate_list_append_variable {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (i : Fin n) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.variable i])=some (values++[MvPolynomial.X i]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma prefix_get_some {α : Type} {xs ys : List α} (h : xs <+: ys)
    {i : ℕ} {v : α} (hi : xs[i]?=some v) : ys[i]?=some v := by
  obtain ⟨tail,rfl⟩ := h
  have hBound : i < xs.length := List.getElem?_eq_some_iff.mp hi |>.1
  rw [List.getElem?_append_left hBound]
  exact hi
lemma append_lookup_last {α : Type} (xs : List α) (v : α) :
    (xs++[v])[xs.length]?=some v := by simp
lemma valid_circuit_of_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (outputs : List ℕ)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values)
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hScalar : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hOutput : ∀ o∈outputs, ∃ v, values[o]?=some v) :
    ValidCircuit P ⟨gs,outputs⟩ := by
  classical
  have hFraction := polynomialCircuitValues_fraction P (⟨gs,outputs⟩ : ArithmeticCircuit n) hNoDiv
  change circuitValues P ⟨gs,outputs⟩=(gateListPolynomials P gs).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  refine ⟨hScalar,_,hFraction,?_⟩
  intro o ho
  obtain ⟨v,hv⟩ := hOutput o ho
  exact ⟨_,v,by simpa only [List.getElem?_map,hv,Option.map_some],rfl⟩
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_presentation_degree_pos (P : CoefficientPresentation) : 0<P.degree := by
  cases P with
  | rational => exact Nat.zero_lt_one
  | number f hf => exact Irreducible.natDegree_pos hf
  | finite p hp f hf =>
    letI : Fact p.Prime := ⟨hp⟩
    exact Irreducible.natDegree_pos hf
lemma valid_scalar_one (P : CoefficientPresentation) : P.ValidScalar [1] := by
  refine ⟨by have h := coefficient_presentation_degree_pos P; simp only [List.length_singleton]; omega,?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    have hq1 : q=1 := List.mem_singleton.mp hq
    subst q
    simp only [Rat.den_one,Rat.num_one]
    exact ⟨trivial,by norm_num,by exact_mod_cast hp.one_lt⟩
lemma scalar_one (P : CoefficientPresentation) : P.scalar [1]=1 := by
  simp [CoefficientPresentation.scalar]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma fraction_add_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a d,.mul c b,
      .add gs.length (gs.length+1),.mul b d])=
      some (values++[A*D,C*B,A*D+C*B,B*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun,←hLen]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
lemma fraction_sub_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a d,.mul c b,
      .sub gs.length (gs.length+1),.mul b d])=
      some (values++[A*D,C*B,A*D-C*B,B*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun,←hLen]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
lemma fraction_mul_pair_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a b,.mul c d])=
      some (values++[A*B,C*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
abbrev PolynomialFractionPair (K : Type) [Field K] (n : ℕ) :=
  MvPolynomial (Fin n) K × MvPolynomial (Fin n) K
noncomputable def PolynomialFractionPair.value {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) : FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap (MvPolynomial (Fin n) K) _ p.1 / algebraMap (MvPolynomial (Fin n) K) _ p.2
noncomputable def PolynomialFractionPair.add {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2+q.1*p.2,p.2*q.2)
noncomputable def PolynomialFractionPair.sub {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2-q.1*p.2,p.2*q.2)
noncomputable def PolynomialFractionPair.mul {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.1,p.2*q.2)
noncomputable def PolynomialFractionPair.div {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2,p.2*q.1)
noncomputable def polynomialFractionGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (PolynomialFractionPair P.Field n)) :
    ArithmeticGate n → Option (PolynomialFractionPair P.Field n)
  | .variable i => some (MvPolynomial.X i,1)
  | .constant cs => some (MvPolynomial.C (P.scalar cs),1)
  | .add a b => do return (←prior[a]?).add (←prior[b]?)
  | .sub a b => do return (←prior[a]?).sub (←prior[b]?)
  | .mul a b => do return (←prior[a]?).mul (←prior[b]?)
  | .div a b => do return (←prior[a]?).div (←prior[b]?)
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma list_forall_two_lookup_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {i : ℕ} {y : β} (hy : ys[i]?=some y) :
    ∃ x, xs[i]?=some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | @cons x z xs ys hx ht ih =>
    cases i with
    | zero =>
      have he : z=y := Option.some.inj hy
      subst y
      exact ⟨x,rfl,hx⟩
    | succ i =>
      exact ih hy
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compile_fraction_gate_polynomial_correct {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (values : List (MvPolynomial (Fin n) P.Field))
    (prior : List (PolynomialFractionPair P.Field n)) (g : ArithmeticGate n)
    (p : PolynomialFractionPair P.Field n)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hOne : values[0]?=some 1)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires prior)
    (hGate : polynomialFractionGateValue P prior g=some p) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileFractionGate gs wires g).1=some out ∧
      values <+: out ∧ out.length=(compileFractionGate gs wires g).1.length ∧
      out[(compileFractionGate gs wires g).2.1]?=some p.1 ∧
      out[(compileFractionGate gs wires g).2.2]?=some p.2 := by
  cases g with
  | «variable» i =>
    have he : (MvPolynomial.X i,1)=p := Option.some.inj hGate
    subst p
    refine ⟨values++[MvPolynomial.X i],gate_list_append_variable P gs values i hRun,
      ⟨_,rfl⟩,?_,?_,?_⟩
    · simp [compileFractionGate,hLen]
    · simpa only [compileFractionGate,←hLen] using append_lookup_last values (MvPolynomial.X i)
    · exact prefix_get_some (List.prefix_append _ _) hOne
  | «constant» cs =>
    have he : (MvPolynomial.C (P.scalar cs),1)=p := Option.some.inj hGate
    subst p
    refine ⟨values++[MvPolynomial.C (P.scalar cs)],gate_list_append_constant P gs values cs hRun,
      ⟨_,rfl⟩,?_,?_,?_⟩
    · simp [compileFractionGate,hLen]
    · simpa only [compileFractionGate,←hLen] using append_lookup_last values (MvPolynomial.C (P.scalar cs))
    · exact prefix_get_some (List.prefix_append _ _) hOne
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,B.1*A.2,A.1*B.2+B.1*A.2,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_add_block_polynomial_run P gs values wa.1 wa.2 wb.1 wb.2
          A.1 A.2 B.1 B.2 hRun hLen hA.1 hA.2 hB.1 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.add,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.add,←hLen,List.getElem?_append]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,B.1*A.2,A.1*B.2-B.1*A.2,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_sub_block_polynomial_run P gs values wa.1 wa.2 wb.1 wb.2
          A.1 A.2 B.1 B.2 hRun hLen hA.1 hA.2 hB.1 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.sub,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.sub,←hLen,List.getElem?_append]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.1,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_mul_pair_block_polynomial_run P gs values wa.1 wb.1 wa.2 wb.2
          A.1 B.1 A.2 B.2 hRun hA.1 hB.1 hA.2 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.mul,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.mul,←hLen,List.getElem?_append]
  | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,A.2*B.1],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_mul_pair_block_polynomial_run P gs values wa.1 wb.2 wa.2 wb.1
          A.1 B.2 A.2 B.1 hRun hA.1 hB.2 hA.2 hB.1
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.div,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.div,←hLen,List.getElem?_append]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
lemma PolynomialFractionPair.add_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.add q).value=p.value+q.value := by
  have hp' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hp
  have hq' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hq
  simp only [add,value,map_add,map_mul]
  field_simp
  <;> ring

lemma PolynomialFractionPair.sub_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.sub q).value=p.value-q.value := by
  have hp' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hp
  have hq' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hq
  simp only [sub,value,map_sub,map_mul]
  field_simp
  <;> ring

lemma PolynomialFractionPair.mul_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n) :
    (p.mul q).value=p.value*q.value := by simp only [mul,value,map_mul,div_mul_div_comm]

lemma PolynomialFractionPair.div_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n) :
    (p.div q).value=p.value/q.value := by
  simp [div,value,map_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma PolynomialFractionPair.value_ne_zero_iff {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) (hp : p.2≠0) : p.value≠0 ↔ p.1≠0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  constructor
  · intro h hz
    apply h
    simp [value,hz]
  · intro hn
    apply div_ne_zero
    · exact (map_ne_zero_iff _ hinj).mpr hn
    · exact (map_ne_zero_iff _ hinj).mpr hp
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_fraction_gate_value_compatible {n : ℕ} (P : CoefficientPresentation) (prior : List (PolynomialFractionPair P.Field n))
    (hden : ∀ p ∈ prior,p.2≠0) (g : ArithmeticGate n)
    (v : CircuitFunctionField P n) (hv : gateValue P (prior.map PolynomialFractionPair.value) g=some v) :
    ∃ p : PolynomialFractionPair P.Field n,polynomialFractionGateValue P prior g=some p ∧ p.2≠0 ∧ p.value=v := by
  classical
  cases g with
  | «variable» i =>
    refine ⟨(MvPolynomial.X i,1),rfl,one_ne_zero,?_⟩
    simpa only [gateValue,Option.some.injEq,PolynomialFractionPair.value,map_one,div_one] using hv
  | «constant» cs =>
    refine ⟨(MvPolynomial.C (P.scalar cs),1),rfl,one_ne_zero,?_⟩
    simpa only [gateValue,Option.some.injEq,PolynomialFractionPair.value,map_one,div_one] using hv
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.add q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.add_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.sub q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.sub_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.mul q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.mul_value p q).trans hv
  | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    have hqv : q.value≠0 := hv.1
    have hqn : q.1≠0 := (q.value_ne_zero_iff (hden q (List.mem_of_getElem? hb))).mp hqv
    refine ⟨p.div q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) hqn,?_⟩
    have heq : p.value/q.value=v := hv.2
    exact (PolynomialFractionPair.div_value p q).trans heq

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def circuitValueStep {n : ℕ} (P : CoefficientPresentation)
    (acc : Option (List (CircuitFunctionField P n))) (g : ArithmeticGate n) :
    Option (List (CircuitFunctionField P n)):=do
  let prior←acc
  let value←gateValue P prior g
  return prior++[value]
lemma division_free_fold_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior : List (CircuitFunctionField P n))
    (hBound : ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i])
    (hNoDiv : ∀ g∈gs,circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ out,gs.foldl (circuitValueStep P) (some prior)=some out ∧
      out.length=prior.length+gs.length ∧
      ∀ v∈out,∃ p : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  induction gs generalizing prior with
  | nil=>exact ⟨prior,rfl,by simp,hPrior⟩
  | cons g gs ih=>
    have hHead : circuitGateReferencesBelow prior.length g:=by
      have hh:=hBound ⟨0,by simp⟩
      change circuitGateReferencesBelow (prior.length+0) g at hh
      simpa only [Nat.add_zero] using hh
    obtain ⟨v,hValue,p,hPoly⟩:=division_free_gate_polynomial_value P prior g hHead
      (hNoDiv g (by simp)) hPrior
    have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by
      simp [circuitValueStep,hValue]
    have hPriorNext : ∀ w∈prior++[v],∃ q : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) q=w:=by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hPrior w hw
      · have he : w=v:=List.mem_singleton.mp hw
        subst w
        exact ⟨p,hPoly⟩
    have hTail : ∀ i : Fin gs.length,
        circuitGateReferencesBelow ((prior++[v]).length+i.val) gs[i]:=by
      intro i
      have hh:=hBound ⟨i.val+1,by simpa only [List.length_cons] using Nat.add_lt_add_right i.isLt 1⟩
      change circuitGateReferencesBelow (prior.length+(i.val+1)) gs[i] at hh
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
    obtain ⟨out,hOut,hLen,hOutPoly⟩:=ih (prior++[v]) hTail
      (fun g hg=>hNoDiv g (by simp [hg])) hPriorNext
    refine ⟨out,?_,?_,hOutPoly⟩
    · rw [List.foldl_cons,hStep,hOut]
    · simp only [List.length_append,List.length_singleton] at hLen
      simp only [List.length_cons]
      omega
lemma wellformed_division_free_circuit_valid {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n)
    (hScalar : ∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True)
    (hBound : ∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i])
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g)
    (hOutput : ∀ o∈C.outputs,o < C.gates.length) : ValidCircuit P C := by
  classical
  obtain ⟨out,hFold,hLen,hPoly⟩:=division_free_fold_polynomial_values P C.gates []
    (by simpa only [List.length_nil,Nat.zero_add] using hBound) hNoDiv (by simp)
  have hValues : circuitValues P C=some out:=hFold
  have hLength : out.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  refine ⟨hScalar,out,hValues,?_⟩
  intro o ho
  have hO : o < out.length:=by rw [hLength];exact hOutput o ho
  obtain ⟨p,hP⟩:=hPoly out[o] (List.getElem_mem hO)
  exact ⟨out[o],p,List.getElem?_eq_getElem hO,hP⟩
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma gate_value_success_references_below {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n) (v : CircuitFunctionField P n)
    (hValue : gateValue P prior g=some v) : circuitGateReferencesBelow prior.length g := by
  classical
  cases g with
  | «variable» i | constant cs => trivial
  | add a b | sub a b | mul a b | div a b =>
    constructor
    · by_contra hBound
      have hNone : prior[a]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      simp [gateValue,hNone] at hValue
    · by_contra hBound
      have hNone : prior[b]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      cases hA : prior[a]? <;> simp [gateValue,hNone,hA] at hValue
lemma circuit_value_fold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (circuitValueStep P) none=none := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    rw [List.foldl_cons,show circuitValueStep P none g=none from rfl,ih]
lemma circuit_value_fold_success_bounds {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior out : List (CircuitFunctionField P n))
    (hFold : gs.foldl (circuitValueStep P) (some prior)=some out) :
    out.length=prior.length+gs.length ∧
      ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i] := by
  classical
  induction gs generalizing prior out with
  | nil=>
    have he : prior=out:=Option.some.inj hFold
    subst out
    exact ⟨by simp,fun i=>Fin.elim0 i⟩
  | cons g gs ih=>
    cases hGate : gateValue P prior g with
    | none=>
      have hStep : circuitValueStep P (some prior) g=none:=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v=>
      have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep] at hFold
      obtain ⟨hLen,hTail⟩:=ih (prior++[v]) out hFold
      constructor
      · simp only [List.length_append,List.length_singleton] at hLen
        simp only [List.length_cons]
        omega
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · change circuitGateReferencesBelow (prior.length+0) g
          simpa only [Nat.add_zero] using gate_value_success_references_below P prior g v hGate
        · have hh:=hTail j
          change circuitGateReferencesBelow (prior.length+(j.val+1)) gs[j]
          simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
lemma valid_circuit_reference_bounds {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C) :
    (∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i]) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by
  obtain ⟨values,hValues,hOutputs⟩:=hValid.2
  obtain ⟨hLen,hRefs⟩:=circuit_value_fold_success_bounds P C.gates [] values hValues
  have hLength : values.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  constructor
  · simpa only [List.length_nil,Nat.zero_add] using hRefs
  · intro o ho
    obtain ⟨v,p,hGet,hPoly⟩:=hOutputs o ho
    have hBound : o < values.length:=by
      by_contra hBad
      have hNone : values[o]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      rw [hNone] at hGet
      cases hGet
    simpa only [hLength] using hBound
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compile_fraction_gates_correct {n : ℕ} (P : CoefficientPresentation)
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (values : List (MvPolynomial (Fin n) P.Field))
    (prior : List (PolynomialFractionPair P.Field n))
    (result : List (CircuitFunctionField P n))
    (hFold : input.foldl (circuitValueStep P) (some (prior.map PolynomialFractionPair.value))=
      some result)
    (hDen : ∀ p∈prior,p.2≠0)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hOne : values[0]?=some 1)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires prior) :
    ∃ (pairs : List (PolynomialFractionPair P.Field n))
      (out : List (MvPolynomial (Fin n) P.Field)),
      result=pairs.map PolynomialFractionPair.value ∧
      (∀ p∈pairs,p.2≠0) ∧
      gateListPolynomials P (compileFractionGates input gs wires).1=some out ∧
      values <+: out ∧ out.length=(compileFractionGates input gs wires).1.length ∧
      List.Forall₂ (fun w q => out[w.1]?=some q.1 ∧ out[w.2]?=some q.2)
        (compileFractionGates input gs wires).2 pairs := by
  induction input generalizing gs wires values prior result with
  | nil =>
    refine ⟨prior,values,(Option.some.inj hFold).symm,hDen,hRun,⟨[],by simp⟩,hLen,hRelation⟩
  | cons g input ih =>
    cases hGate : gateValue P (prior.map PolynomialFractionPair.value) g with
    | none =>
      have hStep : circuitValueStep P (some (prior.map PolynomialFractionPair.value)) g=none := by
        simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v =>
      obtain ⟨p,hPairGate,hpDen,hpVal⟩ :=
        polynomial_fraction_gate_value_compatible P prior hDen g v hGate
      obtain ⟨next,hNext,hPrefix,hNextLen,hNum,hDenom⟩ :=
        compile_fraction_gate_polynomial_correct P gs wires values prior g p
          hRun hLen hOne hRelation hPairGate
      have hStep : circuitValueStep P (some (prior.map PolynomialFractionPair.value)) g=
          some ((prior++[p]).map PolynomialFractionPair.value) := by
        simp [circuitValueStep,hGate,hpVal]
      rw [List.foldl_cons,hStep] at hFold
      have hNewDen : ∀ q∈prior++[p],q.2≠0 := by
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact hDen q hq
        · have he : q=p := List.mem_singleton.mp hq
          simpa only [he] using hpDen
      have hNewRelation : List.Forall₂
          (fun w q => next[w.1]?=some q.1 ∧ next[w.2]?=some q.2)
          (wires++[(compileFractionGate gs wires g).2]) (prior++[p]) := by
        apply List.rel_append
        · exact hRelation.imp (fun w q h =>
            ⟨prefix_get_some hPrefix h.1,prefix_get_some hPrefix h.2⟩)
        · exact List.Forall₂.cons ⟨hNum,hDenom⟩ List.Forall₂.nil
      obtain ⟨pairs,out,hResult,hPairsDen,hOut,hOutPrefix,hOutLen,hOutRelation⟩ :=
        ih (compileFractionGate gs wires g).1 (wires++[(compileFractionGate gs wires g).2])
          next (prior++[p]) result hFold hNewDen hNext hNextLen
          (prefix_get_some hPrefix hOne) hNewRelation
      exact ⟨pairs,out,hResult,hPairsDen,hOut,hPrefix.trans hOutPrefix,hOutLen,hOutRelation⟩
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma fraction_pair_output_numerator_wire (wires : List (ℕ × ℕ)) (outputs : List ℕ)
    (j : Fin outputs.length) :
    (fractionPairOutputWires wires outputs)[2*j.val]?=
      some ((wires[outputs[j]]?).getD (0,0)).1 := by
  induction outputs with
  | nil => exact Fin.elim0 j
  | cons o outputs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have he : 2*k.succ.val=(2*k.val+1)+1 := by simp only [Fin.val_succ];omega
      rw [he]
      simpa only [fractionPairOutputWires,List.getElem?_cons_succ,
        List.getElem_cons_succ,Fin.getElem_fin,Fin.val_succ] using ih k
lemma fraction_pair_output_denominator_wire (wires : List (ℕ × ℕ)) (outputs : List ℕ)
    (j : Fin outputs.length) :
    (fractionPairOutputWires wires outputs)[2*j.val+1]?=
      some ((wires[outputs[j]]?).getD (0,0)).2 := by
  induction outputs with
  | nil => exact Fin.elim0 j
  | cons o outputs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have he : 2*k.succ.val+1=((2*k.val+1)+1)+1 := by simp only [Fin.val_succ];omega
      rw [he]
      simpa only [fractionPairOutputWires,List.getElem?_cons_succ,
        List.getElem_cons_succ,Fin.getElem_fin,Fin.val_succ] using ih k
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_fraction_value {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit P C) (values : List (CircuitFunctionField P n))
    (hv : circuitValues P C=some values) (j : Fin C.outputs.length) :
    algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=
      (values[C.outputs[j]]?).getD 0 := by
  classical
  obtain ⟨vs,hvs,hout⟩:=hvalid.2
  have heq : vs=values := Option.some.inj (hvs.symm.trans hv)
  subst vs
  obtain ⟨v,f,hget,hf⟩:=hout C.outputs[j] (List.getElem_mem _)
  let z:=((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  have hz : z=v := by
    dsimp only [z]
    rw [hv]
    change (values[C.outputs[j]]?).getD 0=v
    rw [hget]
    rfl
  have hex : ∃ f : MvPolynomial (Fin n) P.Field,algebraMap _ (CircuitFunctionField P n) f=z :=
    ⟨f,hf.trans hz.symm⟩
  have hh : algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=z := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  simpa only [z,hv,Option.getD_some] using hh

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_fraction_pair_polynomial_output {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) (f : MvPolynomial (Fin n) K) (hp : p.2≠0)
    (h : p.value=algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f) :
    p.1=p.2*f := by
  let α := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hα := IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hden : α p.2≠0 := (map_ne_zero_iff _ hα).mpr hp
  change α p.1/α p.2=α f at h
  have he := (div_eq_iff hden).mp h
  apply hα
  simpa only [map_mul,mul_comm] using he
lemma fraction_circuit_state_correct {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (source : List (CircuitFunctionField P n))
    (hSource : circuitValues P C=some source) :
    let data := compileFractionGates C.gates [.constant [1]] []
    ∃ (pairs : List (PolynomialFractionPair P.Field n))
      (values : List (MvPolynomial (Fin n) P.Field)),
      source=pairs.map PolynomialFractionPair.value ∧
      (∀ p∈pairs,p.2≠0) ∧
      gateListPolynomials P data.1=some values ∧ values.length=data.1.length ∧
      List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧ values[w.2]?=some q.2)
        data.2 pairs := by
  have hRun : gateListPolynomials P (n := n) [.constant [1]]=some [1] := by
    simp [gateListPolynomials,polynomialCircuitStep,polynomialGateValue,scalar_one]
  change C.gates.foldl (circuitValueStep P) (some [])=some source at hSource
  obtain ⟨pairs,values,hValues,hDen,hOut,hPrefix,hLen,hRel⟩ :=
    compile_fraction_gates_correct P C.gates [.constant [1]] [] [1] [] source hSource
      (by simp) hRun rfl rfl List.Forall₂.nil
  exact ⟨pairs,values,hValues,hDen,hOut,hLen,hRel⟩
lemma fraction_pair_output_wires_have_values {α : Type}
    (wires : List (ℕ × ℕ)) (pairs : List (α × α)) (values : List α)
    (outputs : List ℕ)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires pairs)
    (hOutputs : ∀ o∈outputs,∃ p,pairs[o]?=some p) :
    ∀ w∈fractionPairOutputWires wires outputs, ∃ v,values[w]?=some v := by
  induction outputs with
  | nil => simp [fractionPairOutputWires]
  | cons o outputs ih =>
    obtain ⟨p,hp⟩ := hOutputs o (by simp)
    obtain ⟨w,hw,hPair⟩ := list_forall_two_lookup_right hRelation hp
    intro z hz
    simp only [fractionPairOutputWires,hw,Option.getD_some,List.mem_cons] at hz
    rcases hz with rfl|rfl|hz
    · exact ⟨_,hPair.1⟩
    · exact ⟨_,hPair.2⟩
    · exact ih (fun j hj => hOutputs j (by simp [hj])) z hz
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_fraction_gates_division_free {n : ℕ}
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (hGs : ∀ g∈gs, match g with | .div _ _ => False | _ => True) :
    ∀ g∈(compileFractionGates input gs wires).1,
      match g with | .div _ _ => False | _ => True := by
  induction input generalizing gs wires with
  | nil => exact hGs
  | cons g input ih =>
    exact ih _ _ (compile_fraction_gate_division_free gs wires g hGs)
lemma compile_fraction_gate_scalar_valid {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ)) (g : ArithmeticGate n)
    (hGs : ∀ h∈gs, match h with | .constant cs => P.ValidScalar cs | _ => True)
    (hG : match g with | .constant cs => P.ValidScalar cs | _ => True) :
    ∀ h∈(compileFractionGate gs wires g).1,
      match h with | .constant cs => P.ValidScalar cs | _ => True := by
  cases g <;> intro h hh
  all_goals simp only [compileFractionGate,List.mem_append,List.mem_cons,List.mem_singleton] at hh
  all_goals aesop
lemma compile_fraction_gates_scalar_valid {n : ℕ} (P : CoefficientPresentation)
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (hGs : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hInput : ∀ g∈input, match g with | .constant cs => P.ValidScalar cs | _ => True) :
    ∀ g∈(compileFractionGates input gs wires).1,
      match g with | .constant cs => P.ValidScalar cs | _ => True := by
  induction input generalizing gs wires with
  | nil => exact hGs
  | cons g input ih =>
    exact ih _ _ (compile_fraction_gate_scalar_valid P gs wires g hGs
      (hInput g (by simp))) (fun h hh => hInput h (by simp [hh]))
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma fraction_pair_circuit_correctness_proof {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := fractionPairCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      D.gates.length ≤ 1+4*C.gates.length ∧
      ∀ j : Fin C.outputs.length,
        circuitPolynomials P D (fractionDenominatorOutput C j)≠0 ∧
        circuitPolynomials P D (fractionNumeratorOutput C j)=
          circuitPolynomials P D (fractionDenominatorOutput C j)*circuitPolynomials P C j := by
  classical
  let D := fractionPairCircuit C
  let data := compileFractionGates C.gates [.constant [1]] []
  obtain ⟨source,hSource,hSourceOutputs⟩ := hValid.2
  obtain ⟨pairs,values,hValues,hDen,hRun,hLen,hRelation⟩ :=
    fraction_circuit_state_correct P C source hSource
  change gateListPolynomials P data.1=some values at hRun
  change values.length=data.1.length at hLen
  change List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧ values[w.2]?=some q.2)
    data.2 pairs at hRelation
  have hPairOutputs : ∀ o∈C.outputs,∃ p,pairs[o]?=some p := by
    intro o ho
    obtain ⟨v,f,hGet,hPoly⟩ := hSourceOutputs o ho
    rw [hValues,List.getElem?_map] at hGet
    cases hp : pairs[o]? with
    | none => simp [hp] at hGet
    | some p => exact ⟨p,rfl⟩
  have hNoDiv : ∀ g∈D.gates,match g with | .div _ _ => False | _ => True :=
    compile_fraction_gates_division_free C.gates [.constant [1]] [] (by simp)
  have hScalar : ∀ g∈D.gates,match g with | .constant cs => P.ValidScalar cs | _ => True :=
    compile_fraction_gates_scalar_valid P C.gates [.constant [1]] []
      (by simp [valid_scalar_one]) hValid.1
  have hOutputs : ∀ o∈D.outputs,∃ p,values[o]?=some p :=
    fraction_pair_output_wires_have_values data.2 pairs values C.outputs hRelation hPairOutputs
  have hDValid : ValidCircuit P D :=
    valid_circuit_of_polynomial_run P D.gates D.outputs values hRun hNoDiv hScalar hOutputs
  have hFraction := polynomialCircuitValues_fraction P D hNoDiv
  change circuitValues P D=(gateListPolynomials P data.1).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  have hCount := compile_fraction_gates_length C.gates [.constant [1]] []
  refine ⟨hDValid,hNoDiv,by simpa only [D,fractionPairCircuit,List.length_singleton] using hCount,?_⟩
  intro j
  obtain ⟨p,hp⟩ := hPairOutputs C.outputs[j] (List.getElem_mem _)
  obtain ⟨w,hw,hWire⟩ := list_forall_two_lookup_right hRelation hp
  have hpDen := hDen p (List.mem_of_getElem? hp)
  have hNumWire : D.outputs[fractionNumeratorOutput C j]=w.1 := by
    have hh := fraction_pair_output_numerator_wire data.2 C.outputs j
    rw [hw,Option.getD_some] at hh
    exact (List.getElem?_eq_some_iff.mp hh).2
  have hDenWire : D.outputs[fractionDenominatorOutput C j]=w.2 := by
    have hh := fraction_pair_output_denominator_wire data.2 C.outputs j
    rw [hw,Option.getD_some] at hh
    exact (List.getElem?_eq_some_iff.mp hh).2
  have hNum : circuitPolynomials P D (fractionNumeratorOutput C j)=p.1 := by
    rw [circuitPolynomials_eq_of_polynomial_values P D values hFraction,hNumWire,hWire.1]
    rfl
  have hDenom : circuitPolynomials P D (fractionDenominatorOutput C j)=p.2 := by
    rw [circuitPolynomials_eq_of_polynomial_values P D values hFraction,hDenWire,hWire.2]
    rfl
  rw [hNum,hDenom]
  refine ⟨hpDen,?_⟩
  have hc := circuitPolynomials_fraction_value P C hValid source hSource j
  rw [hValues,List.getElem?_map,hp,Option.map_some,Option.getD_some] at hc
  exact polynomial_fraction_pair_polynomial_output p _ hpDen hc.symm
end APSCounting893.Main
end Component_20

open APSCounting893.Main
theorem solution {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := fractionPairCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      D.gates.length ≤ 1+4*C.gates.length ∧
      ∀ j : Fin C.outputs.length,
        circuitPolynomials P D (fractionDenominatorOutput C j)≠0 ∧
        circuitPolynomials P D (fractionNumeratorOutput C j)=
          circuitPolynomials P D (fractionDenominatorOutput C j)*circuitPolynomials P C j := by
  exact fraction_pair_circuit_correctness_proof P C hValid
