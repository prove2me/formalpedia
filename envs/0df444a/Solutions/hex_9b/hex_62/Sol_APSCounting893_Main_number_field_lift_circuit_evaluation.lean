-- Prove2me | solution 1 for APSCounting893.Main.number_field_lift_circuit_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:39:57.377169+00:00
-- url     : https://prove2.me/submissions/2ee9852e-6af6-43e3-bdb8-7432d30c2f24

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_f1.hex_92.Thm_APSCounting893_Main_constant_parameter_circuit_evaluation
import Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
import Theorems.hex_50.hex_75.Thm_APSCounting893_Main_number_field_scalar_under_root_embedding
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma power_basis_fin_sum (cs : List ℚ) (β : ℂ) :
    (∑ k : Fin cs.length,(cs[k] : ℂ)*β^k.val)=
      ∑ i ∈ Finset.range cs.length,(cs[i]! : ℂ)*β^i := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some,Fin.getElem_fin]
lemma coefficient_parameter_sparse_evaluation (n : ℕ) (labels : List (List ℚ))
    (y : Fin (n+1) → ℂ) (i : Fin (n+(labels.length+1))) :
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
      (sparsePolynomials .rational (coefficientParameterSparse n labels)
        (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))=
      constantParameterAssignment labels (fun k => y k.castSucc)
        (fun cs => ∑ r ∈ Finset.range cs.length,(cs[r]! : ℂ)*(y (Fin.last n))^r) i := by
  classical
  apply Eq.trans (congrArg (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) y)
    (coefficient_parameter_sparse_polynomial n labels i))
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,constantParameterAssignment,Fin.addCases_left]
    change MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
      (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) ℚ)=y i.castSucc
    exact MvPolynomial.eval₂_X _ _ _
  · simp only [Fin.addCases_right,constantParameterAssignment]
    simp only [Fin.addCases_right,map_sum,map_mul,MvPolynomial.eval₂Hom_C,map_pow,MvPolynomial.eval₂Hom_X']
    exact power_basis_fin_sum ((labels[k.val]?).getD []) (y (Fin.last n))
end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_lift_circuit_polynomial_data (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit .rational (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials .rational (coefficientLiftCircuit C) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i => sparsePolynomials .rational (coefficientParameterSparse n C.constantLabels)
                (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i))
              (circuitPolynomials .rational (constantParameterCircuit C) j) := by
  let S := coefficientParameterSparse n C.constantLabels
  let B := sparseToArithmeticCircuit S
  obtain ⟨hC,hCNoDiv⟩ := constant_parameter_circuit_validity P .rational C hValid hNoDiv
  obtain ⟨hB,hBNoDiv,hBAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness .rational S (coefficient_parameter_sparse_valid n C.constantLabels)
  have hCount : B.outputs.length=n+(C.constantLabels.length+1) :=
    hBCount.trans (coefficient_parameter_sparse_length n C.constantLabels)
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness .rational (constantParameterCircuit C) B
      hC hB (by
        intro g hg
        have h := hCNoDiv g hg
        cases g <;> first | trivial | exact h) (by
        intro g hg
        have h := hBNoDiv g hg
        cases g <;> first | trivial | exact h) hCount
  have hU : (fun i => circuitPolynomials .rational B (Fin.cast hCount.symm i))=
      fun i => sparsePolynomials .rational S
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
end Component_5

section Component_6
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
lemma number_field_lift_circuit_evaluation_proof
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit .rational (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
        Function.Injective φ ∧
        ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
          ∀ (y : Fin (n+1) → ℂ),y (Fin.last n)=β →
            ∀ j : Fin C.outputs.length,
              MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
                (circuitPolynomials .rational (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
              MvPolynomial.eval₂ φ (fun i => y i.castSucc)
                (circuitPolynomials (.number f hf) C j) := by
  obtain ⟨hLift,hLiftNoDiv,hCount,hPolys⟩ :=
    coefficient_lift_circuit_polynomial_data (.number f hf) C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
  obtain ⟨φ,hInjective,hGenerator,hScalars⟩ :=
    number_field_scalar_under_root_embedding f hf β hβ
  refine ⟨hLift,?_,φ,hInjective,hCount,?_⟩
  · intro g hg
    have h := hLiftNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro y hLast j
    have hPolyEval := congrArg (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) y) (hPolys j)
    let U : Fin (n+(C.constantLabels.length+1)) → MvPolynomial (Fin (n+1)) ℚ :=
      fun i => sparsePolynomials .rational (coefficientParameterSparse n C.constantLabels)
        (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)
    let p : MvPolynomial (Fin (n+(C.constantLabels.length+1))) ℚ :=
      circuitPolynomials .rational (constantParameterCircuit C) j
    have hSub := eval_polynomial_substitution (algebraMap ℚ ℂ) U y p
    have hAssignment :
        (fun i => MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
          (sparsePolynomials .rational (coefficientParameterSparse n C.constantLabels)
            (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)))=
        constantParameterAssignment C.constantLabels (fun i => y i.castSucc)
          (fun cs => φ ((CoefficientPresentation.number f hf).scalar cs)) := by
      funext i
      rw [coefficient_parameter_sparse_evaluation]
      have hConstants : (fun cs : List ℚ =>
          ∑ r ∈ Finset.range cs.length,(cs[r]! : ℂ)*(y (Fin.last n))^r)=
          (fun cs => φ ((CoefficientPresentation.number f hf).scalar cs)) := by
        funext cs
        rw [hLast,hScalars cs]
      rw [hConstants]
    have hAssignEval := congrArg (fun a => MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) a p) hAssignment
    have hSem := constant_parameter_circuit_evaluation (.number f hf) .rational C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
      φ (algebraMap ℚ ℂ) (fun i => y i.castSucc) j
    exact hPolyEval.trans (hSub.trans (hAssignEval.trans hSem))
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit .rational (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
        Function.Injective φ ∧
        ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
          ∀ (y : Fin (n+1) → ℂ),y (Fin.last n)=β →
            ∀ j : Fin C.outputs.length,
              MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
                (circuitPolynomials .rational (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
              MvPolynomial.eval₂ φ (fun i => y i.castSucc)
                (circuitPolynomials (.number f hf) C j) := by
  exact APSCounting893.Main.number_field_lift_circuit_evaluation_proof f hf β hβ C hValid hNoDiv
