-- Prove2me | solution 1 for APSCounting893.Main.finite_field_lift_circuit_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:59:13.201467+00:00
-- url     : https://prove2.me/submissions/45d5070a-1cef-4048-9c6e-4fe6a4655e94

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_f1.hex_92.Thm_APSCounting893_Main_constant_parameter_circuit_evaluation
import Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma eval_polynomial_substitution {R K : Type} [CommRing R] [CommRing K]
    (ρ : R →+* K) {n r : ℕ} (U : Fin n → MvPolynomial (Fin r) R)
    (y : Fin r → K) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval₂ ρ y (MvPolynomial.eval₂Hom MvPolynomial.C U p)=
      MvPolynomial.eval₂ ρ (fun i => MvPolynomial.eval₂ ρ y (U i)) p := by
  have hCoeff : (MvPolynomial.eval₂Hom ρ y).comp
      (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)=ρ := by
    ext a
    simp
  change (MvPolynomial.eval₂Hom ρ y) (MvPolynomial.eval₂Hom MvPolynomial.C U p)=_
  rw [MvPolynomial.map_eval₂Hom,hCoeff]
  rfl
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_basis_power_product_over {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (k : ℕ) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) R)^(if i=j then k else 0))=
      MvPolynomial.X j^k := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma power_basis_sparse_polynomial_over (Q : CoefficientPresentation) {n : ℕ} (cs : List ℚ) (j : Fin n) :
    @Eq (MvPolynomial (Fin n) Q.Field)
      ((powerBasisSparse cs j).foldl (fun f term =>
      f+MvPolynomial.C (R:=Q.Field) (Q.scalar term.coefficient)*
        ∏ i : Fin n,MvPolynomial.X i^term.exponent i) 0)
      (
      ∑ k : Fin cs.length,MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,powerBasisSparse,List.map_ofFn,List.sum_ofFn,
    ]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun q => MvPolynomial.C (Q.scalar [cs[k]])*q) (variable_basis_power_product_over j k.val)
lemma coefficient_parameter_sparse_polynomial_over (Q : CoefficientPresentation) (n : ℕ) (labels : List (List ℚ))
    (i : Fin (n+(labels.length+1))) :
    @Eq (MvPolynomial (Fin (n+1)) Q.Field)
      (sparsePolynomials Q (coefficientParameterSparse n labels)
      (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))
      (
      Fin.addCases (fun k : Fin n => MvPolynomial.X k.castSucc)
        (fun k : Fin (labels.length+1) =>
          let cs := ((labels[k.val]?).getD [])
          ∑ r : Fin cs.length,MvPolynomial.C (Q.scalar [cs[r]])*MvPolynomial.X (Fin.last n)^r.val) i) := by
  classical
  have hGet : (coefficientParameterSparse n labels)[Fin.cast (coefficient_parameter_sparse_length n labels).symm i]=
      Fin.addCases
        (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
        (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i := by
    simp only [coefficientParameterSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (Q.scalar [1]) : MvPolynomial (Fin (n+1)) Q.Field)*
      (∏ k : Fin (n+1),(MvPolynomial.X k : MvPolynomial (Fin (n+1)) Q.Field)^
        (if k=i.castSucc then 1 else 0))=(MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) Q.Field)
    rw [scalar_one,MvPolynomial.C_1,one_mul]
    simpa only [pow_one] using (variable_basis_power_product_over (R:=Q.Field) i.castSucc 1)
  · simp only [Fin.addCases_right]
    convert power_basis_sparse_polynomial_over Q ((labels[k.val]?).getD []) (Fin.last n) using 1 <;> rfl
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma scalar_singleton_under_hom (Q : CoefficientPresentation) {K : Type} [Field K]
    (γ : Q.Field →+* K) (q : ℚ) :
    γ (Q.scalar [q])=(q.num : K)/(q.den : K) := by
  simp [CoefficientPresentation.scalar]
lemma scalar_under_hom_generator (P : CoefficientPresentation) {K : Type} [Field K]
    (φ : P.Field →+* K) (cs : List ℚ) :
    φ (P.scalar cs)=∑ i ∈ Finset.range cs.length,
      ((cs[i]!.num : K)/(cs[i]!.den : K))*φ P.generator^i := by
  simp only [CoefficientPresentation.scalar,map_sum,map_mul,map_div₀,map_intCast,map_natCast,map_pow]
lemma power_basis_fin_sum_over {K : Type} [Field K] (cs : List ℚ) (β : K) :
    (∑ k : Fin cs.length,((cs[k].num : K)/(cs[k].den : K))*β^k.val)=
      ∑ i ∈ Finset.range cs.length,((cs[i]!.num : K)/(cs[i]!.den : K))*β^i := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [getElem!_pos cs i.val i.isLt,Fin.getElem_fin]
lemma coefficient_parameter_sparse_evaluation_over (Q : CoefficientPresentation)
    {K : Type} [Field K] (γ : Q.Field →+* K) (n : ℕ) (labels : List (List ℚ))
    (y : Fin (n+1) → K) (i : Fin (n+(labels.length+1))) :
    MvPolynomial.eval₂ γ y
      (sparsePolynomials Q (coefficientParameterSparse n labels)
        (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))=
      constantParameterAssignment labels (fun k => y k.castSucc)
        (fun cs => ∑ r ∈ Finset.range cs.length,
          ((cs[r]!.num : K)/(cs[r]!.den : K))*(y (Fin.last n))^r) i := by
  classical
  apply Eq.trans (congrArg (MvPolynomial.eval₂Hom γ y)
    (coefficient_parameter_sparse_polynomial_over Q n labels i))
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,constantParameterAssignment,Fin.addCases_left]
    exact MvPolynomial.eval₂_X _ _ _
  · simp only [Fin.addCases_right,constantParameterAssignment]
    simp only [Fin.addCases_right,map_sum,map_mul,MvPolynomial.eval₂Hom_C,map_pow,MvPolynomial.eval₂Hom_X']
    simp only [scalar_singleton_under_hom]
    exact power_basis_fin_sum_over ((labels[k.val]?).getD []) (y (Fin.last n))
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_basis_power_product {n : ℕ} (j : Fin n) (k : ℕ) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then k else 0))=
      MvPolynomial.X j^k := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma power_basis_sparse_valid {n : ℕ} (cs : List ℚ) (j : Fin n) :
    ∀ t∈powerBasisSparse cs j,CoefficientPresentation.rational.ValidScalar t.coefficient := by
  intro t ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
  simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma power_basis_sparse_polynomial {n : ℕ} (cs : List ℚ) (j : Fin n) :
    @Eq (MvPolynomial (Fin n) ℚ)
      ((powerBasisSparse cs j).foldl (fun f term =>
      f+MvPolynomial.C (R:=ℚ) (CoefficientPresentation.rational.scalar term.coefficient)*
        ∏ i : Fin n,MvPolynomial.X i^term.exponent i) 0)
      (
      ∑ k : Fin cs.length,MvPolynomial.C (cs[k])*MvPolynomial.X j^k.val) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,powerBasisSparse,List.map_ofFn,List.sum_ofFn,
    rational_scalar_eq_head,List.headD_cons]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun q => MvPolynomial.C (cs[k])*q) (variable_basis_power_product j k.val)
lemma coefficient_parameter_sparse_valid (n : ℕ) (labels : List (List ℚ)) :
    validSparse .rational (coefficientParameterSparse n labels) := by
  intro terms hTerms
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerms
  change ∀ t : SparseTerm (n+1),t∈(Fin.addCases
      (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
      (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i : List (SparseTerm (n+1))) →
      CoefficientPresentation.rational.ValidScalar t.coefficient
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · intro t ht
    simp only [Fin.addCases_left,List.mem_singleton] at ht
    subst t
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · intro t ht
    simp only [Fin.addCases_right] at ht
    exact power_basis_sparse_valid _ _ t ht
lemma coefficient_parameter_sparse_polynomial (n : ℕ) (labels : List (List ℚ))
    (i : Fin (n+(labels.length+1))) :
    @Eq (MvPolynomial (Fin (n+1)) ℚ)
      (sparsePolynomials .rational (coefficientParameterSparse n labels)
      (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))
      (
      Fin.addCases (fun k : Fin n => MvPolynomial.X k.castSucc)
        (fun k : Fin (labels.length+1) =>
          let cs := ((labels[k.val]?).getD [])
          ∑ r : Fin cs.length,MvPolynomial.C (cs[r])*MvPolynomial.X (Fin.last n)^r.val) i) := by
  classical
  have hGet : (coefficientParameterSparse n labels)[Fin.cast (coefficient_parameter_sparse_length n labels).symm i]=
      Fin.addCases
        (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
        (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i := by
    simp only [coefficientParameterSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (CoefficientPresentation.rational.scalar [1]) : MvPolynomial (Fin (n+1)) ℚ)*
      (∏ k : Fin (n+1),(MvPolynomial.X k : MvPolynomial (Fin (n+1)) ℚ)^
        (if k=i.castSucc then 1 else 0))=(MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) ℚ)
    rw [rational_scalar_eq_head,List.headD_cons,MvPolynomial.C_1,one_mul,variable_basis_product]
  · simp only [Fin.addCases_right]
    convert power_basis_sparse_polynomial ((labels[k.val]?).getD []) (Fin.last n) using 1 <;> rfl
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma parameterize_constant_no_division {n : ℕ} (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .div _ _ => False | _ => True) ↔
      (match g with | .div _ _ => False | _ => True) := by
  cases g <;> rfl
lemma parameterize_constant_scalar_valid {n : ℕ} (Q : CoefficientPresentation)
    (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .constant cs => Q.ValidScalar cs | _ => True) := by
  cases g <;> trivial
lemma parameterize_constant_references {n : ℕ} (labels : List (List ℚ))
    (k : ℕ) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) ↔
    (match g with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) := by
  cases g <;> rfl
lemma constant_parameter_circuit_validity (P Q : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit Q (constantParameterCircuit C) ∧
      (∀ g∈(constantParameterCircuit C).gates,match g with | .div _ _ => False | _ => True) := by
  have hTargetNoDiv : ∀ g∈(constantParameterCircuit C).gates,
      match g with | .div _ _ => False | _ => True := by
    intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    have h := hNoDiv g0 hg0
    cases g0 <;> first | trivial | exact h
  refine ⟨?_,hTargetNoDiv⟩
  obtain ⟨hScalars,hReferences,hOutputs⟩ :=
    (division_free_circuit_validity_characterization P C hNoDiv).mp hValid
  apply (division_free_circuit_validity_characterization Q (constantParameterCircuit C) (by
    intro g hg
    have h := hTargetNoDiv g hg
    cases g <;> first | trivial | exact h)).mpr
  refine ⟨?_,?_,?_⟩
  · intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    cases g0 <;> trivial
  · intro i
    have hi : i.val < C.gates.length := by simpa using i.isLt
    let j : Fin C.gates.length := ⟨i.val,hi⟩
    have hGate : (constantParameterCircuit C).gates[i]=
        (C.gates[j]).parameterizeConstant C.constantLabels := by
      change (C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels))[i.val]'(by simpa only [List.length_map] using hi)=
        (C.gates[i.val]'hi).parameterizeConstant C.constantLabels
      rw [List.getElem_map]
    rw [hGate]
    have hRef := hReferences j
    cases hOriginal : C.gates[j] <;>
      simp only [hOriginal,ArithmeticGate.parameterizeConstant] at hRef ⊢ <;>
      first | trivial | exact hRef
  · intro o ho
    simpa using hOutputs o ho
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_lift_circuit_polynomial_data_over (P Q : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hSparse : validSparse Q (coefficientParameterSparse n C.constantLabels)) :
    ValidCircuit Q (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials Q (coefficientLiftCircuit C) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i => sparsePolynomials Q (coefficientParameterSparse n C.constantLabels)
                (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i))
              (circuitPolynomials Q (constantParameterCircuit C) j) := by
  let S := coefficientParameterSparse n C.constantLabels
  let B := sparseToArithmeticCircuit S
  obtain ⟨hC,hCNoDiv⟩ := constant_parameter_circuit_validity P Q C hValid hNoDiv
  obtain ⟨hB,hBNoDiv,hBAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness Q S hSparse
  have hCount : B.outputs.length=n+(C.constantLabels.length+1) :=
    hBCount.trans (coefficient_parameter_sparse_length n C.constantLabels)
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness Q (constantParameterCircuit C) B
      hC hB (by
        intro g hg
        have h := hCNoDiv g hg
        cases g <;> first | trivial | exact h) (by
        intro g hg
        have h := hBNoDiv g hg
        cases g <;> first | trivial | exact h) hCount
  have hU : (fun i => circuitPolynomials Q B (Fin.cast hCount.symm i))=
      fun i => sparsePolynomials Q S
        (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i) := by
    funext i
    have h := hBPolys (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)
    convert h using 1 <;> congr 1
  refine ⟨hD,?_,hDCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys j
    rw [hU] at h
    exact h
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_lift_circuit_evaluation_over_proof
    (P Q : CoefficientPresentation) {K : Type} [Field K]
    (φ : P.Field →+* K) (γ : Q.Field →+* K) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hSparse : validSparse Q (coefficientParameterSparse n C.constantLabels)) :
    ValidCircuit Q (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ (y : Fin (n+1) → K),y (Fin.last n)=φ P.generator →
          ∀ j : Fin C.outputs.length,
            MvPolynomial.eval₂ γ y
              (circuitPolynomials Q (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
            MvPolynomial.eval₂ φ (fun i => y i.castSucc)
              (circuitPolynomials P C j) := by

  obtain ⟨hLift,hLiftNoDiv,hCount,hPolys⟩ :=
    coefficient_lift_circuit_polynomial_data_over P Q C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h) hSparse
  refine ⟨hLift,?_,hCount,?_⟩
  · intro g hg
    have h := hLiftNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro y hLast j
    have hPolyEval := congrArg (MvPolynomial.eval₂Hom γ y) (hPolys j)
    let U : Fin (n+(C.constantLabels.length+1)) → MvPolynomial (Fin (n+1)) Q.Field :=
      fun i => sparsePolynomials Q (coefficientParameterSparse n C.constantLabels)
        (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)
    let p : MvPolynomial (Fin (n+(C.constantLabels.length+1))) Q.Field :=
      circuitPolynomials Q (constantParameterCircuit C) j
    have hSub := eval_polynomial_substitution γ U y p
    have hAssignment :
        (fun i => MvPolynomial.eval₂ γ y
          (sparsePolynomials Q (coefficientParameterSparse n C.constantLabels)
            (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)))=
        constantParameterAssignment C.constantLabels (fun i => y i.castSucc)
          (fun cs => φ (P.scalar cs)) := by
      funext i
      rw [coefficient_parameter_sparse_evaluation_over]
      have hConstants : (fun cs : List ℚ =>
          ∑ r ∈ Finset.range cs.length,((cs[r]!.num : K)/(cs[r]!.den : K))*(y (Fin.last n))^r)=
          (fun cs => φ (P.scalar cs)) := by
        funext cs
        rw [hLast,scalar_under_hom_generator]
      rw [hConstants]
    have hAssignEval := congrArg (fun a => MvPolynomial.eval₂Hom γ a p) hAssignment
    have hSem := constant_parameter_circuit_evaluation P Q C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
      φ γ (fun i => y i.castSucc) j
    exact hPolyEval.trans (hSub.trans (hAssignEval.trans hSem))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_parameter_sparse_valid_over (Q : CoefficientPresentation)
    (n : ℕ) (labels : List (List ℚ))
    (hScalars : ∀ cs∈labels,∀ q∈cs,Q.ValidScalar [q]) :
    validSparse Q (coefficientParameterSparse n labels) := by
  classical
  intro terms hTerms
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerms
  change ∀ t : SparseTerm (n+1),t∈(Fin.addCases
      (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
      (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n))
        i : List (SparseTerm (n+1))) → Q.ValidScalar t.coefficient
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · intro t ht
    simp only [Fin.addCases_left,List.mem_singleton] at ht
    subst t
    exact valid_scalar_one Q
  · intro t ht
    simp only [Fin.addCases_right] at ht
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ht
    have hSelected : ∀ q∈((labels[k.val]?).getD []),Q.ValidScalar [q] := by
      cases hLookup : labels[k.val]? with
      | none => simp only [Option.getD_none,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
      | some cs =>
        simp only [Option.getD_some]
        exact hScalars cs (List.mem_of_getElem? hLookup)
    exact hSelected _ (List.getElem_mem _)
lemma constant_label_valid (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (cs : List ℚ) (hcs : cs∈C.constantLabels) : P.ValidScalar cs := by
  change cs∈C.gates.filterMap _ at hcs
  obtain ⟨g,hg,h⟩ := List.mem_filterMap.mp hcs
  cases g <;> simp only [Option.some.injEq,reduceCtorEq] at h
  rename_i ds
  subst ds
  exact hValid.1 (.constant cs) hg
lemma finite_valid_scalar_singleton_transfer
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (cs : List ℚ) (hcs : (CoefficientPresentation.finite p hp f hf).ValidScalar cs)
    (q : ℚ) (hq : q∈cs) :
    (CoefficientPresentation.finite p hp g hg).ValidScalar [q] := by
  refine ⟨?_,?_⟩
  · have h := coefficient_presentation_degree_pos (CoefficientPresentation.finite p hp g hg)
    simp only [List.length_singleton]
    omega
  · intro r hr
    have he : r=q := List.mem_singleton.mp hr
    subst r
    exact hcs.2 q hq
lemma finite_coefficient_parameter_sparse_valid
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C) :
    validSparse (.finite p hp g hg) (coefficientParameterSparse n C.constantLabels) := by
  apply coefficient_parameter_sparse_valid_over
  intro cs hcs q hq
  exact finite_valid_scalar_singleton_transfer p hp f g hf hg cs
    (constant_label_valid (.finite p hp f hf) C hValid cs hcs) q hq
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_field_lift_circuit_evaluation_proof
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K]
    (φ : (CoefficientPresentation.finite p hp f hf).Field →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    ValidCircuit (.finite p hp g hg) (coefficientLiftCircuit C) ∧
      (∀ gate∈(coefficientLiftCircuit C).gates,match gate with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ (y : Fin (n+1) → K),
          y (Fin.last n)=φ (CoefficientPresentation.finite p hp f hf).generator →
          ∀ j : Fin C.outputs.length,
            MvPolynomial.eval₂ γ y
              (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
            MvPolynomial.eval₂ φ (fun i => y i.castSucc)
              (circuitPolynomials (.finite p hp f hf) C j) := by
  exact coefficient_lift_circuit_evaluation_over_proof
    (.finite p hp f hf) (.finite p hp g hg) φ γ C hValid hNoDiv
    (finite_coefficient_parameter_sparse_valid p hp f g hf hg C hValid)
end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K]
    (φ : (CoefficientPresentation.finite p hp f hf).Field →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    ValidCircuit (.finite p hp g hg) (coefficientLiftCircuit C) ∧
      (∀ gate∈(coefficientLiftCircuit C).gates,match gate with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ (y : Fin (n+1) → K),
          y (Fin.last n)=φ (CoefficientPresentation.finite p hp f hf).generator →
          ∀ j : Fin C.outputs.length,
            MvPolynomial.eval₂ γ y
              (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
            MvPolynomial.eval₂ φ (fun i => y i.castSucc)
              (circuitPolynomials (.finite p hp f hf) C j) := by
  exact APSCounting893.Main.finite_field_lift_circuit_evaluation_proof p hp f g hf hg K φ γ C hValid hNoDiv
