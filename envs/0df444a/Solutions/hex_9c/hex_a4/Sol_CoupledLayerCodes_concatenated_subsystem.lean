-- Prove2me | solution 1 for CoupledLayerCodes.concatenated_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:53:55.146576+00:00
-- url     : https://prove2.me/submissions/740d459b-9531-4a4a-8d6b-d6108c33057c

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

namespace P2M_9ca4b908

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


lemma symp_layerAt_slice {Q1 Q2 : Type*} (P : Pauli (Q1 × Q2)) (q2 : Q2) (Y R : Pauli Q1)
    (hY : ∀ q1, P (q1, q2) = Y q1) : symp P (layerAt q2 R) = symp Y R := by
  rw [symp_layerAt_right, symp_comm Y R]
  unfold symp
  apply Finsupp.sum_congr
  intro q1 _
  rw [hY, sym1_comm]

lemma mem_perp {I Ω : Type*} (F : I → Ω →₀ ZMod 2) (v : Ω →₀ ZMod 2) :
    v ∈ perp F ↔ ∀ i, dot (F i) v = 0 := by
  unfold perp dot
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have := congrFun h i
    simpa using this
  · intro h
    funext i
    simpa using h i

/-- `ofType τ` as a linear map. -/
noncomputable def ofTypeL {Ω : Type*} (τ : PauliType) : (Ω →₀ ZMod 2) →ₗ[ZMod 2] Pauli Ω where
  toFun := ofType τ
  map_add' := ofType_add' τ
  map_smul' := ofType_smul τ

/-! ### Generic layered products -/

section Generic

variable {E A Q1 Q2 : Type*}

/-- `∏_{q₂ ∈ δ₂(a)} τ(ε(v))^{(q₂)}`. -/
noncomputable def genProd (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (v : E →₀ ZMod 2) (a : A) : Pauli (Q1 × Q2) :=
  ∑ q2 ∈ (δ2 a).support, layerAt q2 (ofType τ (lin ε v))

lemma genProd_zero (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2) (a : A) :
    genProd τ ε δ2 0 a = 0 := by
  unfold genProd
  simp only [map_zero, ofType_zero]
  unfold layerAt
  simp [relabel_zero]

lemma genProd_add (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (v w : E →₀ ZMod 2) (a : A) :
    genProd τ ε δ2 (v + w) a = genProd τ ε δ2 v a + genProd τ ε δ2 w a := by
  unfold genProd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q2 _
  unfold layerAt
  rw [map_add, ofType_add', relabel_add]

lemma genProd_smul (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (c : ZMod 2) (v : E →₀ ZMod 2) (a : A) :
    genProd τ ε δ2 (c • v) a = c • genProd τ ε δ2 v a := by
  unfold genProd
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q2 _
  unfold layerAt
  rw [map_smul, ofType_smul, relabel_smul]

lemma isPure_genProd (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (v : E →₀ ZMod 2) (a : A) : IsPureType τ (genProd τ ε δ2 v a) :=
  isPure_sum _ _ (fun q2 _ => isPure_layerAt q2 ⟨_, rfl⟩)

lemma genProd_apply (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (v : E →₀ ZMod 2) (a : A) (q1 : Q1) (q2 : Q2) :
    genProd τ ε δ2 v a (q1, q2) = δ2 a q2 • ofType τ (lin ε v) q1 := by
  unfold genProd
  rw [Finsupp.finsetSum_apply]
  simp only [layerAt_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [Finsupp.mem_support_iff] at h
    rw [zmod2_ne_zero h, one_smul]
  · rw [Finsupp.notMem_support_iff] at h
    rw [h, zero_smul]

lemma genSum_apply (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (μ : A →₀ (E →₀ ZMod 2)) (q1 : Q1) (q2 : Q2) :
    (μ.sum (fun a v => genProd τ ε δ2 v a)) (q1, q2) =
      ofType τ (lin ε (μ.sum (fun a v => δ2 a q2 • v))) q1 := by
  rw [Finsupp.sum_apply]
  simp only [genProd_apply]
  have hL : ∀ w : E →₀ ZMod 2, ofType τ (lin ε w) q1 =
      ((Finsupp.lapply q1).comp ((ofTypeL τ).comp (lin ε))) w := fun w => rfl
  rw [hL, map_finsuppSum]
  apply Finsupp.sum_congr
  intro a _
  rw [map_smul, ← hL]

lemma genSum_proj (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (μ : A →₀ (E →₀ ZMod 2)) (p : (E →₀ ZMod 2) →ₗ[ZMod 2] (E →₀ ZMod 2))
    (hp : ∀ q2, p (μ.sum (fun a v => δ2 a q2 • v)) = μ.sum (fun a v => δ2 a q2 • v)) :
    μ.sum (fun a v => genProd τ ε δ2 v a) =
      (μ.mapRange p p.map_zero).sum (fun a v => genProd τ ε δ2 v a) := by
  apply Finsupp.ext
  rintro ⟨q1, q2⟩
  rw [genSum_apply, genSum_apply, Finsupp.sum_mapRange_index (fun a => smul_zero _)]
  have h : μ.sum (fun a v => δ2 a q2 • p v) = μ.sum (fun a v => δ2 a q2 • v) := by
    rw [← hp q2, map_finsuppSum]
    simp only [map_smul]
  rw [h]

lemma genSum_symp (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (μ : A →₀ (E →₀ ZMod 2)) (q2 : Q2) (R : Pauli Q1) :
    symp (μ.sum (fun a v => genProd τ ε δ2 v a)) (layerAt q2 R) =
      symp (ofType τ (lin ε (μ.sum (fun a v => δ2 a q2 • v)))) R :=
  symp_layerAt_slice _ q2 _ _ (fun q1 => genSum_apply τ ε δ2 μ q1 q2)

lemma genSpan_repr (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    {x : Pauli (Q1 × Q2)}
    (hx : x ∈ Submodule.span (ZMod 2)
      (Set.range (fun p : E × A => genProd τ ε δ2 (Finsupp.single p.1 1) p.2))) :
    ∃ μ : A →₀ (E →₀ ZMod 2), x = μ.sum (fun a v => genProd τ ε δ2 v a) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨e, a⟩, rfl⟩ := hx
    exact ⟨Finsupp.single a (Finsupp.single e 1),
      by rw [Finsupp.sum_single_index (genProd_zero τ ε δ2 a)]⟩
  | zero => exact ⟨0, by rw [Finsupp.sum_zero_index]⟩
  | add x y _ _ hx hy =>
    obtain ⟨μ, rfl⟩ := hx
    obtain ⟨ν, rfl⟩ := hy
    exact ⟨μ + ν, by
      rw [Finsupp.sum_add_index' (fun a => genProd_zero τ ε δ2 a)
        (fun a v w => genProd_add τ ε δ2 v w a)]⟩
  | smul k x _ hx =>
    obtain ⟨μ, rfl⟩ := hx
    refine ⟨k • μ, ?_⟩
    rw [Finsupp.sum_smul_index' (fun a => genProd_zero τ ε δ2 a), Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro a _
    rw [genProd_smul]

/-- Gauge fixing of a layered product: if every layer slice lies in `U`, the product can be
rewritten with coefficients in `U`. -/
lemma genSum_fix (τ : PauliType) (ε : E → Q1 →₀ ZMod 2) (δ2 : A → Q2 →₀ ZMod 2)
    (U : Submodule (ZMod 2) (E →₀ ZMod 2)) (μ : A →₀ (E →₀ ZMod 2))
    (hU : ∀ q2, μ.sum (fun a v => δ2 a q2 • v) ∈ U) :
    ∃ μ' : A →₀ (E →₀ ZMod 2), (∀ a, μ' a ∈ U) ∧
      μ.sum (fun a v => genProd τ ε δ2 v a) = μ'.sum (fun a v => genProd τ ε δ2 v a) := by
  obtain ⟨U', hU'⟩ := U.exists_isCompl
  refine ⟨μ.mapRange (U.projection U' hU') (map_zero _), ?_, ?_⟩
  · intro a
    rw [Finsupp.mapRange_apply]
    exact Submodule.projection_apply_mem hU' _
  · exact genSum_proj τ ε δ2 μ _ (fun q2 => Submodule.projection_apply_of_mem_left hU' (hU q2))

end Generic

/-! ### The CSS coupled-layer data -/

section CSS

variable {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*} (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz)

lemma alpha_sum (a2 : A2) (μ : Ex →₀ ZMod 2) :
    μ.sum (fun e c => c • D.α e a2) =
      D.layX a2 (Xop (lin D.KX.ε' μ)) +
        ∑ q2 ∈ (D.C2.δ a2).support, D.lay1 q2 (Xop (lin D.KX.ε μ)) := by
  induction μ using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    simp only [map_zero, Xop, ofType_zero, CSSCLData.layX, CSSCLData.lay1, relabel_zero,
      Finset.sum_const_zero, add_zero]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index', hf, hg]
    · simp only [map_add, Xop, ofType_add', CSSCLData.layX, CSSCLData.lay1, relabel_add,
        Finset.sum_add_distrib]
      abel
    · intro _; exact zero_smul _ _
    · intro _ _ _; exact add_smul _ _ _
  | single e c =>
    rw [Finsupp.sum_single_index (by exact zero_smul _ _)]
    simp only [lin, Finsupp.linearCombination_single, Xop, ofType_smul, CSSCLData.α,
      CSSCLData.layX, CSSCLData.lay1, relabel_smul, smul_add, Finset.smul_sum]

lemma beta_sum (b2 : B2) (ν : Ez →₀ ZMod 2) :
    ν.sum (fun e c => c • D.β e b2) =
      D.layZ b2 (Zop (lin D.KZ.ε' ν)) +
        ∑ q2 ∈ (D.C2.d b2).support, D.lay1 q2 (Zop (lin D.KZ.ε ν)) := by
  induction ν using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    simp only [map_zero, Zop, ofType_zero, CSSCLData.layZ, CSSCLData.lay1, relabel_zero,
      Finset.sum_const_zero, add_zero]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index', hf, hg]
    · simp only [map_add, Zop, ofType_add', CSSCLData.layZ, CSSCLData.lay1, relabel_add,
        Finset.sum_add_distrib]
      abel
    · intro _; exact zero_smul _ _
    · intro _ _ _; exact add_smul _ _ _
  | single e c =>
    rw [Finsupp.sum_single_index (by exact zero_smul _ _)]
    simp only [lin, Finsupp.linearCombination_single, Zop, ofType_smul, CSSCLData.β,
      CSSCLData.layZ, CSSCLData.lay1, relabel_smul, smul_add, Finset.smul_sum]

lemma exProd_eq (μ : Ex →₀ ZMod 2) (a2 : A2) :
    D.exProd μ a2 = genProd .X D.KX.ε D.C2.δ μ a2 := by
  unfold CSSCLData.exProd
  induction μ using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index, genProd_zero]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index', hf, hg, genProd_add]
    · intro _; exact zero_smul _ _
    · intro _ _ _; exact add_smul _ _ _
  | single e c =>
    rw [Finsupp.sum_single_index (by exact zero_smul _ _)]
    have : Finsupp.single e c = c • Finsupp.single e (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, genProd_smul]
    congr 1
    unfold CSSCLData.exLayer genProd
    simp only [lin, Finsupp.linearCombination_single, one_smul, Xop]

lemma ezProd_eq (ν : Ez →₀ ZMod 2) (b2 : B2) :
    D.ezProd ν b2 = genProd .Z D.KZ.ε D.C2.d ν b2 := by
  unfold CSSCLData.ezProd
  induction ν using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index, genProd_zero]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index', hf, hg, genProd_add]
    · intro _; exact zero_smul _ _
    · intro _ _ _; exact add_smul _ _ _
  | single e c =>
    rw [Finsupp.sum_single_index (by exact zero_smul _ _)]
    have : Finsupp.single e c = c • Finsupp.single e (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, genProd_smul]
    congr 1
    unfold CSSCLData.ezLayer genProd
    simp only [lin, Finsupp.linearCombination_single, one_smul, Zop]

lemma exLayer_eq (e : Ex) (a2 : A2) :
    D.exLayer e a2 = genProd .X D.KX.ε D.C2.δ (Finsupp.single e 1) a2 := by
  unfold CSSCLData.exLayer genProd
  simp only [lin, Finsupp.linearCombination_single, one_smul, Xop]

lemma ezLayer_eq (e : Ez) (b2 : B2) :
    D.ezLayer e b2 = genProd .Z D.KZ.ε D.C2.d (Finsupp.single e 1) b2 := by
  unfold CSSCLData.ezLayer genProd
  simp only [lin, Finsupp.linearCombination_single, one_smul, Zop]

end CSS

end P2M_9ca4b908

open P2M_9ca4b908

theorem solution {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ μ ∈ LinearMap.ker (lin D.KX.ε'), ∀ a2,
      μ.sum (fun e c => c • D.α e a2) =
        ∑ q2 ∈ (D.C2.δ a2).support, D.lay1 q2 (Xop (lin D.KX.ε μ))) ∧
    (∀ ν ∈ LinearMap.ker (lin D.KZ.ε'), ∀ b2,
      ν.sum (fun e c => c • D.β e b2) =
        ∑ q2 ∈ (D.C2.d b2).support, D.lay1 q2 (Zop (lin D.KZ.ε ν))) ∧
    codeSwitch D.gaugeGroup D.layerStabs = D.gaugeFixedGroup ∧
    (Submodule.comap (lin D.KX.ε) (perp D.C1.d) = LinearMap.ker (lin D.KX.ε') →
      Submodule.comap (lin D.KZ.ε) (perp D.C1.δ) = LinearMap.ker (lin D.KZ.ε') →
      D.gaugeFixedGroup =
        D.Sconcat (Submodule.map (lin D.KX.ε) (LinearMap.ker (lin D.KX.ε')))
          (Submodule.map (lin D.KZ.ε) (LinearMap.ker (lin D.KZ.ε')))) := by
  -- the layer stabilizers
  have hstabX : ∀ (a1 : A1) (q2 : Q2), IsPureType .X (layerAt q2 (Xop (D.C1.δ a1))) :=
    fun a1 q2 => isPure_layerAt q2 ⟨_, rfl⟩
  have hstabZ : ∀ (b1 : B1) (q2 : Q2), IsPureType .Z (layerAt q2 (Zop (D.C1.d b1))) :=
    fun b1 q2 => isPure_layerAt q2 ⟨_, rfl⟩
  have hXZ : ∀ (a1 : A1) (q2 : Q2) (b1 : B1) (q2' : Q2),
      symp (layerAt q2 (Xop (D.C1.δ a1))) (layerAt q2' (Zop (D.C1.d b1))) = 0 := by
    intro a1 q2 b1 q2'
    rw [symp_layerAt_layerAt, symp_X_Z, hD.1.2.2 a1 b1, ite_self]
  have hLcomm : ∀ m ∈ D.layerStabs, ∀ m' ∈ D.layerStabs, symp m m' = 0 := by
    rintro m (⟨⟨a1, q2⟩, rfl⟩ | ⟨⟨b1, q2⟩, rfl⟩) m' (⟨⟨a1', q2'⟩, rfl⟩ | ⟨⟨b1', q2'⟩, rfl⟩)
    · exact symp_pureX (hstabX a1 q2) (hstabX a1' q2')
    · exact hXZ a1 q2 b1' q2'
    · rw [symp_comm]; exact hXZ a1' q2' b1 q2
    · exact symp_pureZ (hstabZ b1 q2) (hstabZ b1' q2')
  have hLspan : ∀ l ∈ Submodule.span (ZMod 2) D.layerStabs, ∀ m ∈ D.layerStabs,
      symp l m = 0 := by
    intro l hl m hm
    induction hl using Submodule.span_induction with
    | mem x hx => exact hLcomm x hx m hm
    | zero => exact symp_zero_left m
    | add x y _ _ hx hy => rw [symp_add_left, hx, hy, add_zero]
    | smul k x _ hx => rw [symp_smul_left, hx, mul_zero]
  -- generators of the gauge-fixed group
  have hgfX : ∀ μ ∈ Submodule.comap (lin D.KX.ε) (perp D.C1.d), ∀ a2,
      genProd .X D.KX.ε D.C2.δ μ a2 ∈ D.gaugeFixedGroup := by
    intro μ hμ a2
    apply Submodule.subset_span
    exact Or.inl (Or.inr ⟨μ, hμ, a2, (exProd_eq D μ a2).symm⟩)
  have hgfZ : ∀ ν ∈ Submodule.comap (lin D.KZ.ε) (perp D.C1.δ), ∀ b2,
      genProd .Z D.KZ.ε D.C2.d ν b2 ∈ D.gaugeFixedGroup := by
    intro ν hν b2
    apply Submodule.subset_span
    exact Or.inr ⟨ν, hν, b2, (ezProd_eq D ν b2).symm⟩
  have hLgf : Submodule.span (ZMod 2) D.layerStabs ≤ D.gaugeFixedGroup :=
    Submodule.span_mono (fun m hm => Or.inl (Or.inl hm))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ hμ a2
    rw [alpha_sum, LinearMap.mem_ker.mp hμ]
    simp only [Xop, ofType_zero, CSSCLData.layX, relabel_zero, zero_add]
  · intro ν hν b2
    rw [beta_sum, LinearMap.mem_ker.mp hν]
    simp only [Zop, ofType_zero, CSSCLData.layZ, relabel_zero, zero_add]
  · apply le_antisymm
    · unfold codeSwitch
      rw [Submodule.span_le]
      rintro s (hs | ⟨hs𝒢, hscomm⟩)
      · exact Submodule.subset_span (Or.inl (Or.inl hs))
      · unfold CSSCLData.gaugeGroup at hs𝒢
        rw [Submodule.span_union, Submodule.span_union] at hs𝒢
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hs𝒢
        obtain ⟨l, hl, x, hx, rfl⟩ := Submodule.mem_sup.mp hy
        have hExL : Set.range (fun p : Ex × A2 => D.exLayer p.1 p.2) =
            Set.range (fun p : Ex × A2 =>
              genProd .X D.KX.ε D.C2.δ (Finsupp.single p.1 1) p.2) := by
          congr 1
          funext p
          exact exLayer_eq D p.1 p.2
        have hEzL : Set.range (fun p : Ez × B2 => D.ezLayer p.1 p.2) =
            Set.range (fun p : Ez × B2 =>
              genProd .Z D.KZ.ε D.C2.d (Finsupp.single p.1 1) p.2) := by
          congr 1
          funext p
          exact ezLayer_eq D p.1 p.2
        rw [hExL] at hx
        rw [hEzL] at hz
        have hxX : IsPureType .X x :=
          isPure_span _ (by rintro _ ⟨p, rfl⟩; exact isPure_genProd _ _ _ _ _) hx
        have hzZ : IsPureType .Z z :=
          isPure_span _ (by rintro _ ⟨p, rfl⟩; exact isPure_genProd _ _ _ _ _) hz
        obtain ⟨μ, rfl⟩ := genSpan_repr _ _ _ hx
        obtain ⟨ν, rfl⟩ := genSpan_repr _ _ _ hz
        have hxc : ∀ q2 b1, symp (μ.sum (fun a v => genProd .X D.KX.ε D.C2.δ v a))
            (layerAt q2 (Zop (D.C1.d b1))) = 0 := by
          intro q2 b1
          have hm : layerAt q2 (Zop (D.C1.d b1)) ∈ D.layerStabs := Or.inr ⟨(b1, q2), rfl⟩
          have h := hscomm _ hm
          rw [symp_add_left, symp_add_left, hLspan l hl _ hm, symp_pureZ hzZ (hstabZ b1 q2),
            zero_add, add_zero] at h
          exact h
        have hzc : ∀ q2 a1, symp (ν.sum (fun a v => genProd .Z D.KZ.ε D.C2.d v a))
            (layerAt q2 (Xop (D.C1.δ a1))) = 0 := by
          intro q2 a1
          have hm : layerAt q2 (Xop (D.C1.δ a1)) ∈ D.layerStabs := Or.inl ⟨(a1, q2), rfl⟩
          have h := hscomm _ hm
          rw [symp_add_left, symp_add_left, hLspan l hl _ hm, symp_pureX hxX (hstabX a1 q2),
            zero_add, zero_add] at h
          exact h
        have hUX : ∀ q2, μ.sum (fun a v => D.C2.δ a q2 • v) ∈
            Submodule.comap (lin D.KX.ε) (perp D.C1.d) := by
          intro q2
          rw [Submodule.mem_comap, mem_perp]
          intro b1
          have h := hxc q2 b1
          rw [genSum_symp] at h
          rw [dot_comm']
          exact (symp_X_Z _ _).symm.trans h
        have hUZ : ∀ q2, ν.sum (fun a v => D.C2.d a q2 • v) ∈
            Submodule.comap (lin D.KZ.ε) (perp D.C1.δ) := by
          intro q2
          rw [Submodule.mem_comap, mem_perp]
          intro a1
          have h := hzc q2 a1
          rw [genSum_symp] at h
          rw [dot_comm']
          exact (symp_Z_X _ _).symm.trans h
        obtain ⟨μ', hμ', hμeq⟩ := genSum_fix .X D.KX.ε D.C2.δ _ μ hUX
        obtain ⟨ν', hν', hνeq⟩ := genSum_fix .Z D.KZ.ε D.C2.d _ ν hUZ
        rw [hμeq, hνeq]
        refine Submodule.add_mem _ (Submodule.add_mem _ (hLgf hl) ?_) ?_
        · exact Submodule.sum_mem _ (fun a _ => hgfX _ (hμ' a) a)
        · exact Submodule.sum_mem _ (fun a _ => hgfZ _ (hν' a) a)
    · unfold CSSCLData.gaugeFixedGroup
      rw [Submodule.span_le]
      rintro P ((hP | ⟨μ, hμ, a2, rfl⟩) | ⟨ν, hν, b2, rfl⟩)
      · exact Submodule.subset_span (Or.inl hP)
      · apply Submodule.subset_span
        refine Or.inr ⟨?_, ?_⟩
        · unfold CSSCLData.exProd Finsupp.sum
          refine Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span (Or.inl (Or.inr ⟨(e, a2), rfl⟩))
        · rintro m (⟨⟨a1, q2⟩, rfl⟩ | ⟨⟨b1, q2⟩, rfl⟩)
          · rw [exProd_eq]
            exact symp_pureX (isPure_genProd _ _ _ _ _) (hstabX a1 q2)
          · rw [exProd_eq]
            unfold genProd
            rw [symp_sum_left]
            apply Finset.sum_eq_zero
            intro q2' _
            rw [symp_layerAt_layerAt]
            split_ifs
            · rw [Submodule.mem_comap, mem_perp] at hμ
              show symp (Xop _) (Zop _) = 0
              rw [symp_X_Z, dot_comm']
              exact hμ b1
            · rfl
      · apply Submodule.subset_span
        refine Or.inr ⟨?_, ?_⟩
        · unfold CSSCLData.ezProd Finsupp.sum
          refine Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span (Or.inr ⟨(e, b2), rfl⟩)
        · rintro m (⟨⟨a1, q2⟩, rfl⟩ | ⟨⟨b1, q2⟩, rfl⟩)
          · rw [ezProd_eq]
            unfold genProd
            rw [symp_sum_left]
            apply Finset.sum_eq_zero
            intro q2' _
            rw [symp_layerAt_layerAt]
            split_ifs
            · rw [Submodule.mem_comap, mem_perp] at hν
              show symp (Zop _) (Xop _) = 0
              rw [symp_Z_X, dot_comm']
              exact hν a1
            · rfl
          · rw [ezProd_eq]
            exact symp_pureZ (isPure_genProd _ _ _ _ _) (hstabZ b1 q2)
  · intro h1 h2
    unfold CSSCLData.gaugeFixedGroup CSSCLData.Sconcat
    rw [h1, h2]
    have hsX : {P | ∃ μ ∈ LinearMap.ker (lin D.KX.ε'), ∃ a2, P = D.exProd μ a2} =
        {P | ∃ μ ∈ Submodule.map (lin D.KX.ε) (LinearMap.ker (lin D.KX.ε')), ∃ a2,
          P = ∑ q2 ∈ (D.C2.δ a2).support, layerAt q2 (Xop μ)} := by
      ext P
      constructor
      · rintro ⟨μ, hμ, a2, rfl⟩
        exact ⟨lin D.KX.ε μ, Submodule.mem_map_of_mem hμ, a2, exProd_eq D μ a2⟩
      · rintro ⟨μ', hμ', a2, rfl⟩
        obtain ⟨μ, hμ, rfl⟩ := Submodule.mem_map.mp hμ'
        exact ⟨μ, hμ, a2, (exProd_eq D μ a2).symm⟩
    have hsZ : {P | ∃ ν ∈ LinearMap.ker (lin D.KZ.ε'), ∃ b2, P = D.ezProd ν b2} =
        {P | ∃ ν ∈ Submodule.map (lin D.KZ.ε) (LinearMap.ker (lin D.KZ.ε')), ∃ b2,
          P = ∑ q2 ∈ (D.C2.d b2).support, layerAt q2 (Zop ν)} := by
      ext P
      constructor
      · rintro ⟨ν, hν, b2, rfl⟩
        exact ⟨lin D.KZ.ε ν, Submodule.mem_map_of_mem hν, b2, ezProd_eq D ν b2⟩
      · rintro ⟨ν', hν', b2, rfl⟩
        obtain ⟨ν, hν, rfl⟩ := Submodule.mem_map.mp hν'
        exact ⟨ν, hν, b2, (ezProd_eq D ν b2).symm⟩
    rw [hsX, hsZ]
