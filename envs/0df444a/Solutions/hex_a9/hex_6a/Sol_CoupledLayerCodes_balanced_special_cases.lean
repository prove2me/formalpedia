-- Prove2me | solution 1 for CoupledLayerCodes.balanced_special_cases
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:54:43.502586+00:00
-- url     : https://prove2.me/submissions/3306fb53-7426-4930-8cd5-3b8ba865ca52

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open CoupledLayerCodes

namespace P2M_a96a3668

open Classical

/-! ### The single-qubit form -/

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma sym1_comm (a b : Pauli1) : sym1 a b = sym1 b a := by
  simp only [sym1]; ring

lemma sym1_smul_left (k : ZMod 2) (a b : Pauli1) : sym1 (k • a) b = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-! ### Bilinearity and symmetry of `symp` -/

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  unfold symp
  simp [sym1_zero_right]

lemma symp_add_left {Ω : Type*} (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [Finsupp.sum_add_index']
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_add_right {Ω : Type*} (P R R' : Pauli Ω) :
    symp P (R + R') = symp P R + symp P R' := by
  unfold symp
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.add_apply, sym1_add_right]

lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (P : ι → Pauli Ω) (R : Pauli Ω) :
    symp (∑ i ∈ s, P i) R = ∑ i ∈ s, symp (P i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_sum_right {Ω ι : Type*} (s : Finset ι) (P : Pauli Ω) (R : ι → Pauli Ω) :
    symp P (∑ i ∈ s, R i) = ∑ i ∈ s, symp P (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_right, ih]

lemma symp_comm {Ω : Type*} (P R : Pauli Ω) : symp P R = symp R P := by
  classical
  unfold symp
  rw [Finsupp.sum_of_support_subset P (Finset.subset_union_left (s₂ := R.support)) _
      (by intro q _; exact sym1_zero_left _),
    Finsupp.sum_of_support_subset R (Finset.subset_union_right (s₁ := P.support)) _
      (by intro q _; exact sym1_zero_left _)]
  apply Finset.sum_congr rfl
  intro q _
  exact sym1_comm _ _

lemma symp_smul_left {Ω : Type*} (k : ZMod 2) (P R : Pauli Ω) :
    symp (k • P) R = k * symp P R := by
  unfold symp
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro q _
    exact sym1_smul_left _ _ _
  · intro q; exact sym1_zero_left _

lemma symp_smul_right {Ω : Type*} (k : ZMod 2) (P R : Pauli Ω) :
    symp P (k • R) = k * symp P R := by
  rw [symp_comm, symp_smul_left, symp_comm]

/-! ### Relabelling -/

lemma symp_relabel_left {X Y : Type*} (σ : X → Y) (P : Pauli X) (R : Pauli Y) :
    symp (relabel σ P) R = P.sum (fun x a => sym1 a (R (σ x))) := by
  unfold symp relabel
  rw [Finsupp.sum_mapDomain_index]
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_relabel_disj {X Y Z : Type*} (f : X → Z) (g : Y → Z) (h : ∀ x y, f x ≠ g y)
    (P : Pauli X) (R : Pauli Y) : symp (relabel f P) (relabel g R) = 0 := by
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  exact h x y hy.symm

lemma symp_relabel_inj {X Z : Type*} (f : X → Z) (hf : Function.Injective f)
    (P R : Pauli X) : symp (relabel f P) (relabel f R) = symp P R := by
  rw [symp_relabel_left]
  unfold symp relabel
  apply Finsupp.sum_congr
  intro x _
  rw [Finsupp.mapDomain_apply hf]

lemma relabel_zero {X Y : Type*} (σ : X → Y) : relabel σ (0 : Pauli X) = 0 := by
  unfold relabel; exact Finsupp.mapDomain_zero

lemma relabel_add {X Y : Type*} (σ : X → Y) (P P' : Pauli X) :
    relabel σ (P + P') = relabel σ P + relabel σ P' := by
  unfold relabel; exact Finsupp.mapDomain_add

lemma relabel_smul {X Y : Type*} (σ : X → Y) (c : ZMod 2) (P : Pauli X) :
    relabel σ (c • P) = c • relabel σ P := by
  unfold relabel; exact Finsupp.mapDomain_smul c P

lemma relabel_sum {X Y ι : Type*} (σ : X → Y) (s : Finset ι) (P : ι → Pauli X) :
    relabel σ (∑ i ∈ s, P i) = ∑ i ∈ s, relabel σ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relabel_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, relabel_add, ih]

/-! ### Overlaps over `𝔽₂` -/

lemma dot_eq_sum {Ω : Type*} (u v : Ω →₀ ZMod 2) : dot u v = v.sum (fun q c => c * u q) := by
  simp only [dot, dotL, Finsupp.linearCombination_apply, smul_eq_mul]

lemma dot_comm' {Ω : Type*} (u v : Ω →₀ ZMod 2) : dot u v = dot v u := by
  classical
  rw [dot_eq_sum, dot_eq_sum,
    Finsupp.sum_of_support_subset v (Finset.subset_union_right (s₁ := u.support)) _ (by simp),
    Finsupp.sum_of_support_subset u (Finset.subset_union_left (s₂ := v.support)) _ (by simp)]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma zmod2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-! ### Pure types -/

lemma ofType_apply {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) (q : Ω) :
    ofType τ v q = v q • τ.vec := by
  simp [ofType]

lemma Xop_apply {Ω : Type*} (v : Ω →₀ ZMod 2) (q : Ω) : Xop v q = (v q, 0) := by
  simp [Xop, ofType, PauliType.vec]

lemma Zop_apply {Ω : Type*} (v : Ω →₀ ZMod 2) (q : Ω) : Zop v q = (0, v q) := by
  simp [Zop, ofType, PauliType.vec]

lemma symp_ofType {Ω : Type*} (τ : PauliType) (u : Ω →₀ ZMod 2) (R : Pauli Ω) :
    symp (ofType τ u) R = u.sum (fun q c => sym1 (c • τ.vec) (R q)) := by
  unfold symp ofType
  rw [Finsupp.sum_mapRange_index]
  intro q
  simp [sym1]

lemma symp_X_Z {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Xop u) (Zop v) = dot u v := by
  unfold Xop
  rw [symp_ofType, dot_comm', dot_eq_sum]
  apply Finsupp.sum_congr
  intro q _
  simp [sym1, Zop_apply, PauliType.vec]

lemma symp_Z_X {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Zop u) (Xop v) = dot u v := by
  unfold Zop
  rw [symp_ofType, dot_comm', dot_eq_sum]
  apply Finsupp.sum_congr
  intro q _
  simp [sym1, Xop_apply, PauliType.vec]

lemma symp_pureX {Ω : Type*} {P R : Pauli Ω} (hP : IsPureType .X P) (hR : IsPureType .X R) :
    symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma symp_pureZ {Ω : Type*} {P R : Pauli Ω} (hP : IsPureType .Z P) (hR : IsPureType .Z R) :
    symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma ofType_zero {Ω : Type*} (τ : PauliType) : ofType τ (0 : Ω →₀ ZMod 2) = 0 := by
  unfold ofType; simp

lemma ofType_add' {Ω : Type*} (τ : PauliType) (u v : Ω →₀ ZMod 2) :
    ofType τ (u + v) = ofType τ u + ofType τ v := by
  unfold ofType
  exact Finsupp.mapRange_add (fun x y => add_smul x y τ.vec) u v

lemma ofType_smul {Ω : Type*} (τ : PauliType) (c : ZMod 2) (u : Ω →₀ ZMod 2) :
    ofType τ (c • u) = c • ofType τ u := by
  apply Finsupp.ext
  intro q
  rw [Finsupp.smul_apply, ofType_apply, ofType_apply, Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma relabel_ofType {X Y : Type*} (σ : X → Y) (τ : PauliType) (v : X →₀ ZMod 2) :
    relabel σ (ofType τ v) = ofType τ (Finsupp.mapDomain σ v) := by
  unfold relabel ofType
  exact Finsupp.mapDomain_mapRange σ v _ _ (fun x y => add_smul x y τ.vec)

lemma isPure_add {Ω : Type*} {τ : PauliType} {P R : Pauli Ω} (hP : IsPureType τ P)
    (hR : IsPureType τ R) : IsPureType τ (P + R) := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  exact ⟨u + v, (ofType_add' τ u v).symm⟩

lemma isPure_zero {Ω : Type*} (τ : PauliType) : IsPureType τ (0 : Pauli Ω) :=
  ⟨0, (ofType_zero τ).symm⟩

lemma isPure_smul {Ω : Type*} {τ : PauliType} (c : ZMod 2) {P : Pauli Ω}
    (hP : IsPureType τ P) : IsPureType τ (c • P) := by
  obtain ⟨u, rfl⟩ := hP
  exact ⟨c • u, (ofType_smul τ c u).symm⟩

lemma isPure_sum {Ω ι : Type*} {τ : PauliType} (s : Finset ι) (P : ι → Pauli Ω)
    (h : ∀ i ∈ s, IsPureType τ (P i)) : IsPureType τ (∑ i ∈ s, P i) :=
  Finset.sum_induction P (IsPureType τ) (fun _ _ ha hb => isPure_add ha hb) (isPure_zero τ) h

lemma isPure_relabel {X Y : Type*} {τ : PauliType} (σ : X → Y) {P : Pauli X}
    (hP : IsPureType τ P) : IsPureType τ (relabel σ P) := by
  obtain ⟨v, rfl⟩ := hP
  exact ⟨_, relabel_ofType σ τ v⟩

lemma isPure_span {Ω : Type*} {τ : PauliType} (S : Set (Pauli Ω))
    (hS : ∀ P ∈ S, IsPureType τ P) {x : Pauli Ω} (hx : x ∈ Submodule.span (ZMod 2) S) :
    IsPureType τ x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isPure_zero τ
  | add x y _ _ hx hy => exact isPure_add hx hy
  | smul k x _ hx => exact isPure_smul k hx

/-! ### Layers -/

lemma layerAt_apply {Q1 Q2 : Type*} (q2 : Q2) (P : Pauli Q1) (q1 : Q1) (q2' : Q2) :
    layerAt q2 P (q1, q2') = if q2 = q2' then P q1 else 0 := by
  unfold layerAt relabel
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun x y hxy => by simpa using hxy) P q1
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    exact h (by simp at hy; exact hy.2)

lemma symp_layerAt_layerAt {Q1 Q2 : Type*} (q2 q2' : Q2) (P R : Pauli Q1) :
    symp (layerAt q2 P) (layerAt q2' R) = if q2 = q2' then symp P R else 0 := by
  unfold layerAt
  split_ifs with h
  · subst h
    exact symp_relabel_inj _ (fun x y hxy => by simpa using hxy) _ _
  · exact symp_relabel_disj _ _ (fun x y hxy => h (by simp at hxy; exact hxy.2)) _ _

lemma symp_layerAt_right {Q1 Q2 : Type*} (P : Pauli (Q1 × Q2)) (q2 : Q2) (R : Pauli Q1) :
    symp P (layerAt q2 R) = R.sum (fun q1 a => sym1 (P (q1, q2)) a) := by
  rw [symp_comm]
  unfold layerAt
  rw [symp_relabel_left]
  apply Finsupp.sum_congr
  intro x _
  exact sym1_comm _ _

lemma isPure_layerAt {Q1 Q2 : Type*} {τ : PauliType} (q2 : Q2) {P : Pauli Q1}
    (hP : IsPureType τ P) : IsPureType τ (layerAt q2 P) := isPure_relabel _ hP



lemma sym1_smul_right (k : ZMod 2) (a b : Pauli1) : sym1 a (k • b) = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sym1_self (τ : PauliType) : sym1 τ.vec τ.vec = 0 := by
  cases τ <;> decide

lemma support_ofType {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) :
    (ofType τ v).support = v.support := by
  ext q
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ofType_apply]
  constructor
  · intro h h0
    apply h
    rw [h0, zero_smul]
  · intro h h0
    have h1 := zmod2_ne_zero h
    rw [h1, one_smul] at h0
    cases τ <;> simp [PauliType.vec] at h0

lemma symp_pure_same {Ω : Type*} {τ : PauliType} {P R : Pauli Ω} (hP : IsPureType τ P)
    (hR : IsPureType τ R) : symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  beta_reduce
  rw [ofType_apply, sym1_smul_left, sym1_smul_right, sym1_self, mul_zero, mul_zero]

/-- The symplectic form of two operators that are pointwise multiples of fixed single-qubit
Paulis. -/
lemma symp_of_pointwise {Ω : Type*} (P R : Pauli Ω) (a b : Ω → ZMod 2) (σ σ' : Pauli1)
    (hP : ∀ x, P x = a x • σ) (hR : ∀ x, R x = b x • σ') :
    symp P R = (∑ x ∈ P.support, a x * b x) * sym1 σ σ' := by
  unfold symp Finsupp.sum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  beta_reduce
  rw [hP, hR, sym1_smul_left, sym1_smul_right]
  ring

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-! ### Further basic facts -/

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma relabel_comp {X Y Z : Type*} (σ : X → Y) (τ : Y → Z) (P : Pauli X) :
    relabel τ (relabel σ P) = relabel (τ ∘ σ) P := by
  unfold relabel; exact Finsupp.mapDomain_comp.symm

lemma relabel_single {X Y : Type*} (σ : X → Y) (x : X) (a : Pauli1) :
    relabel σ (single x a) = single (σ x) a := by
  unfold relabel single; exact Finsupp.mapDomain_single

lemma symp_single_left {Ω : Type*} (x : Ω) (a : Pauli1) (R : Pauli Ω) :
    symp (single x a) R = sym1 a (R x) := by
  unfold symp single
  exact Finsupp.sum_single_index (sym1_zero_left _)

lemma symp_single_right {Ω : Type*} (P : Pauli Ω) (x : Ω) (a : Pauli1) :
    symp P (single x a) = sym1 (P x) a := by
  rw [symp_comm, symp_single_left, sym1_comm]

lemma pure_pauliAt {Ω : Type*} (τ : PauliType) (x : Ω) : IsPureType τ (pauliAt τ x) := by
  refine ⟨Finsupp.single x 1, ?_⟩
  unfold ofType pauliAt single
  rw [Finsupp.mapRange_single, one_smul]

lemma pure_Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : IsPureType .X (Xop v) := ⟨v, rfl⟩

lemma pure_Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : IsPureType .Z (Zop v) := ⟨v, rfl⟩

lemma support_Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : (Xop v).support = v.support :=
  support_ofType _ v

lemma support_Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : (Zop v).support = v.support :=
  support_ofType _ v

lemma vec_ne_zero (τ : PauliType) : τ.vec ≠ 0 := by
  cases τ <;> decide

lemma support_pauliAt {Ω : Type*} (τ : PauliType) (x : Ω) : (pauliAt τ x).support = {x} := by
  unfold pauliAt single
  exact Finsupp.support_single x (vec_ne_zero τ)

lemma ofType_eq_sum {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) :
    ofType τ v = ∑ x ∈ v.support, pauliAt τ x := by
  apply Finsupp.ext
  intro q
  rw [ofType_apply, Finsupp.finsetSum_apply]
  simp only [pauliAt, single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [zmod2_ne_zero (Finsupp.mem_support_iff.mp h), one_smul]
  · rw [Finsupp.notMem_support_iff.mp h, zero_smul]

lemma relabel_ofType_sum {X Y : Type*} (σ : X → Y) (τ : PauliType) (v : X →₀ ZMod 2) :
    relabel σ (ofType τ v) = ∑ x ∈ v.support, pauliAt τ (σ x) := by
  rw [ofType_eq_sum, relabel_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold pauliAt
  rw [relabel_single]

lemma actR_single {G X : Type*} [Group G] (act : X → G → X) (c : G → Cliff1) (g : G) (x : X)
    (a : Pauli1) : actR act c g (single x a) = single (act x g) (c g a) := by
  unfold actR permute single
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

lemma layerA_pauliAt {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (τ : PauliType) (x : Q1) (F : Pauli Q2) :
    layerA act1 c rep2 elt2 (pauliAt τ x) F =
      ∑ q2 ∈ F.support, single (act1 x (elt2 q2), rep2 q2) (c (elt2 q2) τ.vec) := by
  unfold layerA termE pauliAt
  apply Finset.sum_congr rfl
  intro q2 _
  rw [actR_single, relabel_single]

/-! ### The Hadamard representation -/

lemma emConj_zero {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G)
    (τ : PauliType) (h : gpar γ g = 0) : emConj γ g τ = τ.vec := by
  unfold emConj emCliff hadPow
  have h' : Multiplicative.toAdd (γ g) = 0 := h
  rw [if_pos h']
  rfl

lemma emConj_one {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G)
    (τ : PauliType) (h : gpar γ g = 1) : emConj γ g τ = hadamard τ.vec := by
  unfold emConj emCliff hadPow
  have h' : Multiplicative.toAdd (γ g) = 1 := h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [h', if_neg h10]

lemma had_X : hadamard PauliType.X.vec = PauliType.Z.vec := rfl

lemma had_Z : hadamard PauliType.Z.vec = PauliType.X.vec := rfl

lemma emCliff_rep {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) :
    IsCliffRep (emCliff γ) := by
  intro g h
  unfold emCliff
  rw [map_mul, toAdd_mul]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases (Multiplicative.toAdd (γ g)) with e1 | e1 <;>
  rcases zmod2_cases (Multiplicative.toAdd (γ h)) with e2 | e2 <;>
  rw [e1, e2] <;> apply LinearEquiv.ext <;> intro x <;> simp [hadPow, hadamard, h10, h11]

/-! ### Cell complexes -/

lemma stab_comm {C : Type*} (K : CellCx C) (hK : K.IsValid) : PairwiseCommute K.stab := by
  have key : ∀ a b, symp (Xop (K.cob a)) (Zop (K.bd b)) = 0 := by
    intro a b
    rw [symp_X_Z, dot_comm', dot_eq_sum]
    have h := congrArg (fun v => v b) (hK.2.2.2 a)
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at h
    rw [← h]
    apply Finsupp.sum_congr
    intro q _
    rw [hK.2.1, Finsupp.smul_apply, smul_eq_mul]
  intro c c'
  unfold CellCx.stab
  split_ifs
  · exact symp_pure_same (pure_Xop _) (pure_Xop _)
  · exact key _ _
  · exact symp_zero_right _
  · rw [symp_comm]; exact key _ _
  · exact symp_pure_same (pure_Zop _) (pure_Zop _)
  · exact symp_zero_right _
  · exact symp_zero_left _
  · exact symp_zero_left _
  · exact symp_zero_left _

lemma stab_pure {C : Type} (K : CellCx C) (s : C) : IsPureType (cellType K s) (K.stab s) := by
  unfold cellType CellCx.stab
  split_ifs with h1 h2
  · exact pure_Xop _
  · exact pure_Zop _
  · exact isPure_zero _

lemma nbr_iff {C : Type} (K : CellCx C) (hK : K.IsValid) (q s : C) :
    s ∈ (if K.deg q = 0 then (K.cob q).support ∪ (K.bd q).support else ∅) ↔
      q ∈ (K.stab s).support := by
  constructor
  · intro h
    split_ifs at h with hq
    · rcases Finset.mem_union.mp h with h' | h'
      · have h'' := Finsupp.mem_support_iff.mp h'
        have hs := hK.2.2.1 q s h''
        have hs1 : K.deg s = 1 := by omega
        have hs2 : K.deg s ≠ -1 := by omega
        unfold CellCx.stab
        rw [if_neg hs2, if_pos hs1, Zop, support_ofType, Finsupp.mem_support_iff, hK.2.1]
        exact h''
      · have h'' := Finsupp.mem_support_iff.mp h'
        rw [hK.2.1] at h''
        have hs := hK.2.2.1 s q h''
        have hs1 : K.deg s = -1 := by omega
        unfold CellCx.stab
        rw [if_pos hs1, Xop, support_ofType, Finsupp.mem_support_iff]
        exact h''
    · exact absurd h (Finset.notMem_empty _)
  · intro h
    unfold CellCx.stab at h
    split_ifs at h with h1 h2
    · rw [Xop, support_ofType, Finsupp.mem_support_iff] at h
      have hq := hK.2.2.1 s q h
      have hq0 : K.deg q = 0 := by omega
      rw [if_pos hq0]
      apply Finset.mem_union_right
      rw [Finsupp.mem_support_iff, hK.2.1]
      exact h
    · rw [Zop, support_ofType, Finsupp.mem_support_iff, hK.2.1] at h
      have hs := hK.2.2.1 q s h
      have hq0 : K.deg q = 0 := by omega
      rw [if_pos hq0]
      apply Finset.mem_union_left
      rw [Finsupp.mem_support_iff]
      exact h
    · simp at h

lemma disj_cob_bd {C : Type*} (K : CellCx C) (hK : K.IsValid) (q : C) (hq : K.deg q = 0) :
    Disjoint (K.cob q).support (K.bd q).support := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  have e1 := hK.2.2.1 q s (Finsupp.mem_support_iff.mp h1)
  have h2' := Finsupp.mem_support_iff.mp h2
  rw [hK.2.1] at h2'
  have e2 := hK.2.2.1 s q h2'
  omega

lemma deg_cob {C : Type*} (K : CellCx C) (hK : K.IsValid) (q s : C) (hq : K.deg q = 0)
    (hs : s ∈ (K.cob q).support) : K.deg s = 1 := by
  have e1 := hK.2.2.1 q s (Finsupp.mem_support_iff.mp hs)
  omega

lemma deg_bd {C : Type*} (K : CellCx C) (hK : K.IsValid) (q s : C) (hq : K.deg q = 0)
    (hs : s ∈ (K.bd q).support) : K.deg s = -1 := by
  have h2' := Finsupp.mem_support_iff.mp hs
  rw [hK.2.1] at h2'
  have e2 := hK.2.2.1 s q h2'
  omega

lemma exc_family {G C : Type} [Group G] (act : C → G → C) (hfree : IsFreeRight act)
    (τ : PauliType) : IsExcFamily act (fun x : C => pauliAt τ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [support_pauliAt]
    exact Finset.singleton_nonempty i
  · intro i j hij
    simp only [support_pauliAt]
    exact Finset.disjoint_singleton.mpr hij
  · intro i g
    refine ⟨act i g, ?_⟩
    simp only [support_pauliAt, Finset.image_singleton]
  · intro i g h
    simp only [support_pauliAt, Finset.image_singleton, Finset.singleton_inj] at h
    exact hfree i g h

lemma commX {C1 : Type} (K1 : CellCx C1) (hK1 : K1.IsValid) :
    IsCommPreserving (Sum.elim K1.stab (fun q1 => pauliAt PauliType.X q1))
      (Sum.elim (fun t => if K1.deg t = 1 then pauliAt PauliType.Z t else 0)
        (fun q1 => Xop (K1.cob q1))) := by
  have key : ∀ t q, symp (if K1.deg t = 1 then pauliAt PauliType.Z t else 0) (Xop (K1.cob q)) =
      symp (K1.stab t) (pauliAt PauliType.X q) := by
    intro t q
    unfold CellCx.stab
    by_cases h1 : K1.deg t = 1
    · have h2 : K1.deg t ≠ -1 := by omega
      rw [if_pos h1, if_neg h2, if_pos h1]
      unfold pauliAt
      rw [symp_single_left, symp_single_right, Xop_apply, Zop_apply, hK1.2.1]
      simp [sym1, PauliType.vec]
    · rw [if_neg h1, symp_zero_left]
      by_cases h2 : K1.deg t = -1
      · rw [if_pos h2]
        exact (symp_pure_same (pure_Xop _) (pure_pauliAt _ _)).symm
      · rw [if_neg h2, if_neg h1, symp_zero_left]
  have hZ : ∀ t, IsPureType PauliType.Z
      (if K1.deg t = 1 then pauliAt PauliType.Z t else (0 : Pauli C1)) := by
    intro t
    split_ifs
    · exact pure_pauliAt _ _
    · exact isPure_zero _
  intro x y
  rcases x with t | q <;> rcases y with t' | q' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [stab_comm K1 hK1 t t']
    exact symp_pure_same (hZ t) (hZ t')
  · exact key t q'
  · rw [symp_comm, symp_comm (pauliAt _ _)]
    exact key t' q
  · rw [symp_pure_same (pure_Xop _) (pure_Xop _),
      symp_pure_same (pure_pauliAt _ _) (pure_pauliAt _ _)]

lemma commZ {C1 : Type} (K1 : CellCx C1) (hK1 : K1.IsValid) :
    IsCommPreserving (Sum.elim K1.stab (fun q1 => pauliAt PauliType.Z q1))
      (Sum.elim (fun t => if K1.deg t = -1 then pauliAt PauliType.X t else 0)
        (fun q1 => Zop (K1.bd q1))) := by
  have key : ∀ t q, symp (if K1.deg t = -1 then pauliAt PauliType.X t else 0) (Zop (K1.bd q)) =
      symp (K1.stab t) (pauliAt PauliType.Z q) := by
    intro t q
    unfold CellCx.stab
    by_cases h1 : K1.deg t = -1
    · rw [if_pos h1, if_pos h1]
      unfold pauliAt
      rw [symp_single_left, symp_single_right, Xop_apply, Zop_apply, hK1.2.1]
      simp [sym1, PauliType.vec]
    · rw [if_neg h1, symp_zero_left, if_neg h1]
      by_cases h2 : K1.deg t = 1
      · rw [if_pos h2]
        exact (symp_pure_same (pure_Zop _) (pure_pauliAt _ _)).symm
      · rw [if_neg h2, symp_zero_left]
  have hX : ∀ t, IsPureType PauliType.X
      (if K1.deg t = -1 then pauliAt PauliType.X t else (0 : Pauli C1)) := by
    intro t
    split_ifs
    · exact pure_pauliAt _ _
    · exact isPure_zero _
  intro x y
  rcases x with t | q <;> rcases y with t' | q' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [stab_comm K1 hK1 t t']
    exact symp_pure_same (hX t) (hX t')
  · exact key t q'
  · rw [symp_comm, symp_comm (pauliAt _ _)]
    exact key t' q
  · rw [symp_pure_same (pure_Zop _) (pure_Zop _),
      symp_pure_same (pure_pauliAt _ _) (pure_pauliAt _ _)]


/-! ### The e − m instance -/

section Em

variable {G C1 C2 : Type} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)

lemma Γ_inl (s : C2) (t : C1) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).Γ s (Sum.inl t) =
      if K2.deg s = -1 then (if K1.deg t = 1 then pauliAt PauliType.Z t else 0)
      else (if K1.deg t = -1 then pauliAt PauliType.X t else 0) := rfl

lemma Γ_inr (s : C2) (q : C1) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).Γ s (Sum.inr q) =
      if K2.deg s = -1 then Xop (K1.cob q) else Zop (K1.bd q) := rfl

lemma relabel_layerEmb (P : Pauli (C1 × C2)) :
    relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2)
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).layerEmb P) = P := by
  unfold BCLData.layerEmb
  rw [relabel_comp]
  exact Finsupp.mapDomain_id

lemma em_comm (hK1 : K1.IsValid) (s : C2) :
    IsCommPreserving
      (Sum.elim (emToBCL K1 K2 act1 act2 γ rep2 elt2).h ((emToBCL K1 K2 act1 act2 γ rep2 elt2).e s))
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).Γ s) := by
  intro x y
  by_cases hs : K2.deg s = -1
  · have hΓ : ∀ z, (emToBCL K1 K2 act1 act2 γ rep2 elt2).Γ s z =
        Sum.elim (fun t => if K1.deg t = 1 then pauliAt PauliType.Z t else 0)
          (fun q1 => Xop (K1.cob q1)) z := by
      intro z
      rcases z with t | q
      · rw [Γ_inl, if_pos hs]; rfl
      · show (if K2.deg s = -1 then Xop (K1.cob q) else Zop (K1.bd q)) = Xop (K1.cob q)
        rw [if_pos hs]
    have hgen : ∀ z, Sum.elim (emToBCL K1 K2 act1 act2 γ rep2 elt2).h
        ((emToBCL K1 K2 act1 act2 γ rep2 elt2).e s) z =
        Sum.elim K1.stab (fun q1 => pauliAt PauliType.X q1) z := by
      intro z
      rcases z with t | q
      · rfl
      · show pauliAt (cellType K2 s) q = pauliAt PauliType.X q
        unfold cellType
        rw [if_pos hs]
    rw [hΓ x, hΓ y, hgen x, hgen y]
    exact commX K1 hK1 x y
  · have hΓ : ∀ z, (emToBCL K1 K2 act1 act2 γ rep2 elt2).Γ s z =
        Sum.elim (fun t => if K1.deg t = -1 then pauliAt PauliType.X t else 0)
          (fun q1 => Zop (K1.bd q1)) z := by
      intro z
      rcases z with t | q
      · rw [Γ_inl, if_neg hs]; rfl
      · show (if K2.deg s = -1 then Xop (K1.cob q) else Zop (K1.bd q)) = Zop (K1.bd q)
        rw [if_neg hs]
    have hgen : ∀ z, Sum.elim (emToBCL K1 K2 act1 act2 γ rep2 elt2).h
        ((emToBCL K1 K2 act1 act2 γ rep2 elt2).e s) z =
        Sum.elim K1.stab (fun q1 => pauliAt PauliType.Z q1) z := by
      intro z
      rcases z with t | q
      · rfl
      · show pauliAt (cellType K2 s) q = pauliAt PauliType.Z q
        unfold cellType
        rw [if_neg hs]
    rw [hΓ x, hΓ y, hgen x, hgen y]
    exact commZ K1 hK1 x y

lemma em_valid (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ)
    (h2 : IsEmSymL K2 act2 γ) (hsec : IsLeftSection act2 rep2 elt2) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).IsValid := by
  unfold BCLData.IsValid
  refine ⟨h1.1, h2.1, h1.1, h2.1, emCliff_rep γ, h1.2.1, h2.2.1, h2.2.1, stab_comm K1 hK1,
    stab_comm K2 hK2, h1.2.2.2, h2.2.2.2, fun s => stab_pure K2 s, hsec, hsec,
    fun q s => nbr_iff K2 hK2 q s, ?_⟩
  intro s _
  exact ⟨fun i => pure_pauliAt _ _, exc_family act1 h1.2.1 _, em_comm K1 K2 act1 act2 γ rep2 elt2 hK1 s⟩

lemma em_alpha (q1 : C1) (s : C2) (hs : K2.deg s = -1) :
    relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2)
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) = emAlpha K1 K2 act1 γ rep2 elt2 q1 s := by
  unfold BCLData.A BCLData.aux
  rw [relabel_add, relabel_comp, relabel_layerEmb]
  show relabel (fun x : C1 => (x, s)) (if K2.deg s = -1 then Xop (K1.cob q1) else Zop (K1.bd q1)) +
      layerA act1 (emCliff γ) rep2 elt2 (pauliAt (cellType K2 s) q1) (K2.stab s) = _
  have hc : cellType K2 s = PauliType.X := by unfold cellType; rw [if_pos hs]
  have hst : K2.stab s = Xop (K2.cob s) := by unfold CellCx.stab; rw [if_pos hs]
  rw [if_pos hs, hc, hst, layerA_pauliAt, support_Xop, Xop, relabel_ofType_sum]
  rfl

lemma em_beta (q1 : C1) (s : C2) (hs : K2.deg s = 1) :
    relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2)
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) = emBeta K1 K2 act1 γ rep2 elt2 q1 s := by
  unfold BCLData.A BCLData.aux
  rw [relabel_add, relabel_comp, relabel_layerEmb]
  show relabel (fun x : C1 => (x, s)) (if K2.deg s = -1 then Xop (K1.cob q1) else Zop (K1.bd q1)) +
      layerA act1 (emCliff γ) rep2 elt2 (pauliAt (cellType K2 s) q1) (K2.stab s) = _
  have hs' : K2.deg s ≠ -1 := by omega
  have hc : cellType K2 s = PauliType.Z := by unfold cellType; rw [if_neg hs']
  have hst : K2.stab s = Zop (K2.bd s) := by unfold CellCx.stab; rw [if_neg hs', if_pos hs]
  rw [if_neg hs', hc, hst, layerA_pauliAt, support_Zop, Zop, relabel_ofType_sum]
  rfl

lemma deg_rep (h2 : IsEmSymL K2 act2 γ) (hsec : IsLeftSection act2 rep2 elt2) (s : C2) :
    K2.deg s = if gpar γ (elt2 s) = 0 then K2.deg (rep2 s) else -K2.deg (rep2 s) := by
  have h := h2.2.2.1 (elt2 s) (rep2 s)
  rw [hsec.1 s] at h
  exact h

lemma nbr_eq (q2 : C2) (hq : K2.deg q2 = 0) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).nbr q2 = (K2.cob q2).support ∪ (K2.bd q2).support := by
  show (if K2.deg q2 = 0 then (K2.cob q2).support ∪ (K2.bd q2).support else ∅) = _
  rw [if_pos hq]

lemma em_xi (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) (a1 : C1) (q2 : C2) (ha : K1.deg a1 = -1)
    (hq : K2.deg q2 = 0) :
    relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2)
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B a1 q2) = emXi K1 K2 act1 γ rep2 elt2 a1 q2 := by
  unfold BCLData.B
  rw [relabel_add, relabel_layerEmb, relabel_sum, nbr_eq K1 K2 act1 act2 γ rep2 elt2 q2 hq,
    Finset.sum_union (disj_cob_bd K2 hK2 q2 hq)]
  unfold emXi
  have e1 : layerAt q2 ((emToBCL K1 K2 act1 act2 γ rep2 elt2).h a1) = emLay q2 (Xop (K1.cob a1)) := by
    show layerAt q2 (K1.stab a1) = _
    unfold CellCx.stab
    rw [if_pos ha]
    rfl
  rw [e1]
  congr 1
  rw [Finset.sum_eq_zero (s := (K2.bd q2).support) ?_, add_zero]
  · apply Finset.sum_congr rfl
    intro s hs
    have hs1 := deg_cob K2 hK2 q2 s hq hs
    have hdr := deg_rep K2 act2 γ rep2 elt2 h2 hsec s
    have hda := h1.2.2.1 a1 (elt2 s)
    unfold BCLData.aux
    rw [relabel_comp]
    show relabel (fun x : C1 => (x, rep2 s))
      (if K2.deg (rep2 s) = -1 then
        (if K1.deg (act1 a1 (elt2 s)) = 1 then pauliAt PauliType.Z (act1 a1 (elt2 s)) else 0)
      else (if K1.deg (act1 a1 (elt2 s)) = -1 then pauliAt PauliType.X (act1 a1 (elt2 s)) else 0)) =
      single (act1 a1 (elt2 s), rep2 s) (emConj γ (elt2 s) PauliType.X)
    rcases zmod2_cases (gpar γ (elt2 s)) with hg | hg
    · rw [if_pos hg] at hdr hda
      have r1 : K2.deg (rep2 s) ≠ -1 := by omega
      have r2 : K1.deg (act1 a1 (elt2 s)) = -1 := by omega
      rw [if_neg r1, if_pos r2, emConj_zero γ _ _ hg]
      unfold pauliAt
      rw [relabel_single]
    · have hg' : gpar γ (elt2 s) ≠ 0 := by rw [hg]; decide
      rw [if_neg hg'] at hdr hda
      have r1 : K2.deg (rep2 s) = -1 := by omega
      have r2 : K1.deg (act1 a1 (elt2 s)) = 1 := by omega
      rw [if_pos r1, if_pos r2, emConj_one γ _ _ hg, had_X]
      unfold pauliAt
      rw [relabel_single]
  · intro s hs
    have hs1 := deg_bd K2 hK2 q2 s hq hs
    have hdr := deg_rep K2 act2 γ rep2 elt2 h2 hsec s
    have hda := h1.2.2.1 a1 (elt2 s)
    unfold BCLData.aux
    rw [relabel_comp]
    show relabel (fun x : C1 => (x, rep2 s))
      (if K2.deg (rep2 s) = -1 then
        (if K1.deg (act1 a1 (elt2 s)) = 1 then pauliAt PauliType.Z (act1 a1 (elt2 s)) else 0)
      else (if K1.deg (act1 a1 (elt2 s)) = -1 then pauliAt PauliType.X (act1 a1 (elt2 s)) else 0)) = 0
    rcases zmod2_cases (gpar γ (elt2 s)) with hg | hg
    · rw [if_pos hg] at hdr hda
      have r1 : K2.deg (rep2 s) = -1 := by omega
      have r2 : K1.deg (act1 a1 (elt2 s)) ≠ 1 := by omega
      rw [if_pos r1, if_neg r2, relabel_zero]
    · have hg' : gpar γ (elt2 s) ≠ 0 := by rw [hg]; decide
      rw [if_neg hg'] at hdr hda
      have r1 : K2.deg (rep2 s) ≠ -1 := by omega
      have r2 : K1.deg (act1 a1 (elt2 s)) ≠ -1 := by omega
      rw [if_neg r1, if_neg r2, relabel_zero]

lemma em_zeta (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) (b1 : C1) (q2 : C2) (hb : K1.deg b1 = 1)
    (hq : K2.deg q2 = 0) :
    relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2)
      ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B b1 q2) = emZeta K1 K2 act1 γ rep2 elt2 b1 q2 := by
  unfold BCLData.B
  rw [relabel_add, relabel_layerEmb, relabel_sum, nbr_eq K1 K2 act1 act2 γ rep2 elt2 q2 hq,
    Finset.sum_union (disj_cob_bd K2 hK2 q2 hq)]
  unfold emZeta
  have e1 : layerAt q2 ((emToBCL K1 K2 act1 act2 γ rep2 elt2).h b1) = emLay q2 (Zop (K1.bd b1)) := by
    show layerAt q2 (K1.stab b1) = _
    have hb' : K1.deg b1 ≠ -1 := by omega
    unfold CellCx.stab
    rw [if_neg hb', if_pos hb]
    rfl
  rw [e1]
  congr 1
  rw [Finset.sum_eq_zero (s := (K2.cob q2).support) ?_, zero_add]
  · apply Finset.sum_congr rfl
    intro s hs
    have hs1 := deg_bd K2 hK2 q2 s hq hs
    have hdr := deg_rep K2 act2 γ rep2 elt2 h2 hsec s
    have hda := h1.2.2.1 b1 (elt2 s)
    unfold BCLData.aux
    rw [relabel_comp]
    show relabel (fun x : C1 => (x, rep2 s))
      (if K2.deg (rep2 s) = -1 then
        (if K1.deg (act1 b1 (elt2 s)) = 1 then pauliAt PauliType.Z (act1 b1 (elt2 s)) else 0)
      else (if K1.deg (act1 b1 (elt2 s)) = -1 then pauliAt PauliType.X (act1 b1 (elt2 s)) else 0)) =
      single (act1 b1 (elt2 s), rep2 s) (emConj γ (elt2 s) PauliType.Z)
    rcases zmod2_cases (gpar γ (elt2 s)) with hg | hg
    · rw [if_pos hg] at hdr hda
      have r1 : K2.deg (rep2 s) = -1 := by omega
      have r2 : K1.deg (act1 b1 (elt2 s)) = 1 := by omega
      rw [if_pos r1, if_pos r2, emConj_zero γ _ _ hg]
      unfold pauliAt
      rw [relabel_single]
    · have hg' : gpar γ (elt2 s) ≠ 0 := by rw [hg]; decide
      rw [if_neg hg'] at hdr hda
      have r1 : K2.deg (rep2 s) ≠ -1 := by omega
      have r2 : K1.deg (act1 b1 (elt2 s)) = -1 := by omega
      rw [if_neg r1, if_pos r2, emConj_one γ _ _ hg, had_Z]
      unfold pauliAt
      rw [relabel_single]
  · intro s hs
    have hs1 := deg_cob K2 hK2 q2 s hq hs
    have hdr := deg_rep K2 act2 γ rep2 elt2 h2 hsec s
    have hda := h1.2.2.1 b1 (elt2 s)
    unfold BCLData.aux
    rw [relabel_comp]
    show relabel (fun x : C1 => (x, rep2 s))
      (if K2.deg (rep2 s) = -1 then
        (if K1.deg (act1 b1 (elt2 s)) = 1 then pauliAt PauliType.Z (act1 b1 (elt2 s)) else 0)
      else (if K1.deg (act1 b1 (elt2 s)) = -1 then pauliAt PauliType.X (act1 b1 (elt2 s)) else 0)) = 0
    rcases zmod2_cases (gpar γ (elt2 s)) with hg | hg
    · rw [if_pos hg] at hdr hda
      have r1 : K2.deg (rep2 s) ≠ -1 := by omega
      have r2 : K1.deg (act1 b1 (elt2 s)) ≠ -1 := by omega
      rw [if_neg r1, if_neg r2, relabel_zero]
    · have hg' : gpar γ (elt2 s) ≠ 0 := by rw [hg]; decide
      rw [if_neg hg'] at hdr hda
      have r1 : K2.deg (rep2 s) = -1 := by omega
      have r2 : K1.deg (act1 b1 (elt2 s)) ≠ 1 := by omega
      rw [if_pos r1, if_neg r2, relabel_zero]

end Em

end P2M_a96a3668

theorem solution {G C1 C2 : Type} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).IsValid ∧
    (∀ (q1 : C1) (s : C2), K1.deg q1 = 0 → rep2 s = s → K2.deg s = -1 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) =
        emAlpha K1 K2 act1 γ rep2 elt2 q1 s) ∧
    (∀ (q1 : C1) (s : C2), K1.deg q1 = 0 → rep2 s = s → K2.deg s = 1 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) =
        emBeta K1 K2 act1 γ rep2 elt2 q1 s) ∧
    (∀ a1 q2, K1.deg a1 = -1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B a1 q2) =
        emXi K1 K2 act1 γ rep2 elt2 a1 q2) ∧
    (∀ b1 q2, K1.deg b1 = 1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B b1 q2) =
        emZeta K1 K2 act1 γ rep2 elt2 b1 q2) := by
  refine ⟨P2M_a96a3668.em_valid K1 K2 act1 act2 γ rep2 elt2 hK1 hK2 h1 h2 hsec, ?_, ?_, ?_, ?_⟩
  · intro q1 s _ _ hs
    exact P2M_a96a3668.em_alpha K1 K2 act1 act2 γ rep2 elt2 q1 s hs
  · intro q1 s _ _ hs
    exact P2M_a96a3668.em_beta K1 K2 act1 act2 γ rep2 elt2 q1 s hs
  · intro a1 q2 ha hq _
    exact P2M_a96a3668.em_xi K1 K2 act1 act2 γ rep2 elt2 hK2 h1 h2 hsec a1 q2 ha hq
  · intro b1 q2 hb hq _
    exact P2M_a96a3668.em_zeta K1 K2 act1 act2 γ rep2 elt2 hK2 h1 h2 hsec b1 q2 hb hq
