-- Prove2me | solution 1 for CoupledLayerCodes.css_coupled_layer_eq5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:36:59.533657+00:00
-- url     : https://prove2.me/submissions/b930aa7b-4421-4e90-b7a9-e3b51a52667a

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

namespace P2M_762d518e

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

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma sum_ite_mem_eq_dot {Ω : Type*} (u v : Ω →₀ ZMod 2) (c : ZMod 2) :
    ∑ q ∈ u.support, (if q ∈ v.support then c else 0) = dot u v * c := by
  rw [dot_comm', dot_eq_sum, Finsupp.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finsupp.mem_support_iff] at hq
  rw [zmod2_ne_zero hq, one_mul]
  split_ifs with hv
  · rw [Finsupp.mem_support_iff] at hv
    rw [zmod2_ne_zero hv, one_mul]
  · rw [Finsupp.notMem_support_iff] at hv
    rw [hv, zero_mul]

lemma double_sum_dot {Ω : Type*} (u v : Ω →₀ ZMod 2) (c : ZMod 2) :
    ∑ q ∈ u.support, ∑ q' ∈ v.support, (if q = q' then c else 0) = dot u v * c := by
  simp only [Finset.sum_ite_eq]
  exact sum_ite_mem_eq_dot u v c

lemma double_sum_dot' {Ω : Type*} (u v : Ω →₀ ZMod 2) (c : ZMod 2) :
    ∑ q' ∈ v.support, ∑ q ∈ u.support, (if q = q' then c else 0) = dot u v * c := by
  simp only [Finset.sum_ite_eq']
  rw [sum_ite_mem_eq_dot v u c, dot_comm']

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

lemma ofType_add' {Ω : Type*} (τ : PauliType) (u v : Ω →₀ ZMod 2) :
    ofType τ (u + v) = ofType τ u + ofType τ v := by
  unfold ofType
  exact Finsupp.mapRange_add (fun x y => add_smul x y τ.vec) u v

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
  ⟨0, by simp [ofType]⟩

lemma isPure_sum {Ω ι : Type*} {τ : PauliType} (s : Finset ι) (P : ι → Pauli Ω)
    (h : ∀ i ∈ s, IsPureType τ (P i)) : IsPureType τ (∑ i ∈ s, P i) :=
  Finset.sum_induction P (IsPureType τ) (fun _ _ ha hb => isPure_add ha hb) (isPure_zero τ) h

lemma isPure_relabel {X Y : Type*} {τ : PauliType} (σ : X → Y) {P : Pauli X}
    (hP : IsPureType τ P) : IsPureType τ (relabel σ P) := by
  obtain ⟨v, rfl⟩ := hP
  exact ⟨_, relabel_ofType σ τ v⟩

/-! ### Span of commuting operators -/

lemma isotropic_span {Ω : Type*} (S : Set (Pauli Ω))
    (h : ∀ P ∈ S, ∀ P' ∈ S, symp P P' = 0) : IsIsotropic (Submodule.span (ZMod 2) S) := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact symp_zero_right x
    | add y z _ _ hy hz => rw [symp_add_right, hy, hz, add_zero]
    | smul k y _ hy => rw [symp_smul_right, hy, mul_zero]
  | zero => exact symp_zero_left y
  | add x z _ _ hx hz => rw [symp_add_left, hx, hz, add_zero]
  | smul k x _ hx => rw [symp_smul_left, hx, mul_zero]

/-! ### The layers of the CSS coupled-layer code -/

section Layers

variable {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*} (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz)

lemma lay1_lay1 (q2 q2' : Q2) (P R : Pauli Q1) :
    symp (D.lay1 q2 P) (D.lay1 q2' R) = if q2 = q2' then symp P R else 0 := by
  unfold CSSCLData.lay1
  split_ifs with h
  · subst h
    exact symp_relabel_inj _ (fun x y hxy => by simpa using hxy) _ _
  · exact symp_relabel_disj _ _ (fun x y hxy => h (by simp at hxy; exact hxy.2)) _ _

lemma layX_layX (a2 a2' : A2) (P R : Pauli Qx) :
    symp (D.layX a2 P) (D.layX a2' R) = if a2 = a2' then symp P R else 0 := by
  unfold CSSCLData.layX
  split_ifs with h
  · subst h
    exact symp_relabel_inj _ (fun x y hxy => by simpa using hxy) _ _
  · exact symp_relabel_disj _ _ (fun x y hxy => h (by simp at hxy; exact hxy.2)) _ _

lemma layZ_layZ (b2 b2' : B2) (P R : Pauli Qz) :
    symp (D.layZ b2 P) (D.layZ b2' R) = if b2 = b2' then symp P R else 0 := by
  unfold CSSCLData.layZ
  split_ifs with h
  · subst h
    exact symp_relabel_inj _ (fun x y hxy => by simpa using hxy) _ _
  · exact symp_relabel_disj _ _ (fun x y hxy => h (by simp at hxy; exact hxy.2)) _ _

lemma lay1_layX (q2 : Q2) (a2 : A2) (P : Pauli Q1) (R : Pauli Qx) :
    symp (D.lay1 q2 P) (D.layX a2 R) = 0 := by
  unfold CSSCLData.lay1 CSSCLData.layX
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

lemma lay1_layZ (q2 : Q2) (b2 : B2) (P : Pauli Q1) (R : Pauli Qz) :
    symp (D.lay1 q2 P) (D.layZ b2 R) = 0 := by
  unfold CSSCLData.lay1 CSSCLData.layZ
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

lemma layX_lay1 (a2 : A2) (q2 : Q2) (P : Pauli Qx) (R : Pauli Q1) :
    symp (D.layX a2 P) (D.lay1 q2 R) = 0 := by
  unfold CSSCLData.lay1 CSSCLData.layX
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

lemma layX_layZ (a2 : A2) (b2 : B2) (P : Pauli Qx) (R : Pauli Qz) :
    symp (D.layX a2 P) (D.layZ b2 R) = 0 := by
  unfold CSSCLData.layX CSSCLData.layZ
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

lemma layZ_lay1 (b2 : B2) (q2 : Q2) (P : Pauli Qz) (R : Pauli Q1) :
    symp (D.layZ b2 P) (D.lay1 q2 R) = 0 := by
  unfold CSSCLData.lay1 CSSCLData.layZ
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

lemma layZ_layX (b2 : B2) (a2 : A2) (P : Pauli Qz) (R : Pauli Qx) :
    symp (D.layZ b2 P) (D.layX a2 R) = 0 := by
  unfold CSSCLData.layX CSSCLData.layZ
  exact symp_relabel_disj _ _ (fun x y => by simp) _ _

/-! ### Purity of the four families -/

lemma pure_α (e : Ex) (a2 : A2) : IsPureType .X (D.α e a2) := by
  unfold CSSCLData.α CSSCLData.layX CSSCLData.lay1
  exact isPure_add (isPure_relabel _ ⟨_, rfl⟩)
    (isPure_sum _ _ (fun _ _ => isPure_relabel _ ⟨_, rfl⟩))

lemma pure_ξ (a1 : A1) (q2 : Q2) : IsPureType .X (D.ξ a1 q2) := by
  unfold CSSCLData.ξ CSSCLData.layZ CSSCLData.lay1
  exact isPure_add (isPure_relabel _ ⟨_, rfl⟩)
    (isPure_sum _ _ (fun _ _ => isPure_relabel _ ⟨_, rfl⟩))

lemma pure_β (e : Ez) (b2 : B2) : IsPureType .Z (D.β e b2) := by
  unfold CSSCLData.β CSSCLData.layZ CSSCLData.lay1
  exact isPure_add (isPure_relabel _ ⟨_, rfl⟩)
    (isPure_sum _ _ (fun _ _ => isPure_relabel _ ⟨_, rfl⟩))

lemma pure_ζ (b1 : B1) (q2 : Q2) : IsPureType .Z (D.ζ b1 q2) := by
  unfold CSSCLData.ζ CSSCLData.layX CSSCLData.lay1
  exact isPure_add (isPure_relabel _ ⟨_, rfl⟩)
    (isPure_sum _ _ (fun _ _ => isPure_relabel _ ⟨_, rfl⟩))

/-! ### Commutation of X-type with Z-type terms -/

lemma comm_α_β (hD : D.IsValid) (e : Ex) (a2 : A2) (e' : Ez) (b2 : B2) :
    symp (D.α e a2) (D.β e' b2) = 0 := by
  unfold CSSCLData.α CSSCLData.β
  simp only [symp_add_left, symp_add_right, symp_sum_left, symp_sum_right, layX_layZ, layX_lay1, lay1_layZ, lay1_lay1,
    Finset.sum_const_zero, zero_add]
  rw [double_sum_dot', hD.2.1.2.2 a2 b2, zero_mul]

lemma comm_α_ζ (hD : D.IsValid) (e : Ex) (a2 : A2) (b1 : B1) (q2 : Q2) :
    symp (D.α e a2) (D.ζ b1 q2) = 0 := by
  unfold CSSCLData.α CSSCLData.ζ
  simp only [symp_add_left, symp_add_right, symp_sum_left, symp_sum_right, layX_layX, layX_lay1, lay1_layX, lay1_lay1,
    Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hmem : a2 ∈ (D.C2.δT q2).support ↔ q2 ∈ (D.C2.δ a2).support := by
    simp only [Finsupp.mem_support_iff, hD.2.1.1 q2 a2]
  rw [symp_X_Z, symp_X_Z, ← hD.2.2.1 e b1]
  by_cases h : q2 ∈ (D.C2.δ a2).support
  · rw [if_pos (hmem.mpr h), if_pos h, zmod2_add_self]
  · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h, add_zero]

lemma comm_ξ_β (hD : D.IsValid) (a1 : A1) (q2 : Q2) (e : Ez) (b2 : B2) :
    symp (D.ξ a1 q2) (D.β e b2) = 0 := by
  unfold CSSCLData.ξ CSSCLData.β
  simp only [symp_add_left, symp_add_right, symp_sum_left, symp_sum_right, layZ_layZ, layZ_lay1, lay1_layZ, lay1_lay1,
    Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hmem : b2 ∈ (D.C2.dT q2).support ↔ q2 ∈ (D.C2.d b2).support := by
    simp only [Finsupp.mem_support_iff, hD.2.1.2.1 q2 b2]
  rw [symp_X_Z, symp_X_Z, dot_comm' (D.C1.δ a1), hD.2.2.2 e a1, dot_comm' (D.KZ.ε' e)]
  by_cases h : q2 ∈ (D.C2.d b2).support
  · rw [if_pos (hmem.mpr h), if_pos h, zmod2_add_self]
  · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h, add_zero]

lemma comm_ξ_ζ (hD : D.IsValid) (a1 : A1) (q2 : Q2) (b1 : B1) (q2' : Q2) :
    symp (D.ξ a1 q2) (D.ζ b1 q2') = 0 := by
  unfold CSSCLData.ξ CSSCLData.ζ
  simp only [symp_add_left, symp_add_right, symp_sum_left, symp_sum_right, layZ_layX, layZ_lay1,
    lay1_layX, lay1_lay1, Finset.sum_const_zero, add_zero]
  rw [symp_X_Z, hD.1.2.2 a1 b1, ite_self]

end Layers

end P2M_762d518e

open P2M_762d518e

theorem solution {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ a1 q2 e b2, dot (D.KZ.ε' e) (D.KZ.δ' a1) * D.C2.d b2 q2 =
        dot (D.KZ.ε e) (D.C1.δ a1) * D.C2.d b2 q2) ∧
    (∀ b1 q2 e a2, dot (D.KX.ε' e) (D.KX.d' b1) * D.C2.δ a2 q2 =
        dot (D.KX.ε e) (D.C1.d b1) * D.C2.δ a2 q2) ∧
    (∀ e a2, IsPureType .X (D.α e a2)) ∧ (∀ a1 q2, IsPureType .X (D.ξ a1 q2)) ∧
    (∀ e b2, IsPureType .Z (D.β e b2)) ∧ (∀ b1 q2, IsPureType .Z (D.ζ b1 q2)) ∧
    (∀ P ∈ D.termSet, ∀ P' ∈ D.termSet, symp P P' = 0) ∧
    (∀ a1 q2, D.ξ a1 q2 ∈ D.S0) ∧ (∀ b1 q2, D.ζ b1 q2 ∈ D.S0) ∧
    (∀ a1 q2, D.ξ a1 q2 ∈ codeSwitch D.S0 D.switchSet) ∧
    (∀ b1 q2, D.ζ b1 q2 ∈ codeSwitch D.S0 D.switchSet) ∧
    D.group ≤ codeSwitch D.S0 D.switchSet ∧ IsIsotropic D.group := by
  -- classification of the terms into X-type and Z-type ones
  have hXZ : ∀ P ∈ D.termSet, ∀ R ∈ D.termSet,
      ((∃ e a2, P = D.α e a2) ∨ (∃ a1 q2, P = D.ξ a1 q2)) →
      ((∃ e b2, R = D.β e b2) ∨ (∃ b1 q2, R = D.ζ b1 q2)) → symp P R = 0 := by
    intro P _ R _ hP hR
    rcases hP with ⟨e, a2, rfl⟩ | ⟨a1, q2, rfl⟩ <;>
      rcases hR with ⟨e', b2, rfl⟩ | ⟨b1, q2', rfl⟩
    · exact comm_α_β D hD e a2 e' b2
    · exact comm_α_ζ D hD e a2 b1 q2'
    · exact comm_ξ_β D hD a1 q2 e' b2
    · exact comm_ξ_ζ D hD a1 q2 b1 q2'
  have hcls : ∀ P ∈ D.termSet,
      ((∃ e a2, P = D.α e a2) ∨ (∃ a1 q2, P = D.ξ a1 q2)) ∨
      ((∃ e b2, P = D.β e b2) ∨ (∃ b1 q2, P = D.ζ b1 q2)) := by
    rintro P (((⟨⟨e, a2⟩, rfl⟩ | ⟨⟨e, b2⟩, rfl⟩) | ⟨⟨a1, q2⟩, rfl⟩) | ⟨⟨b1, q2⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨e, a2, rfl⟩)
    · exact Or.inr (Or.inl ⟨e, b2, rfl⟩)
    · exact Or.inl (Or.inr ⟨a1, q2, rfl⟩)
    · exact Or.inr (Or.inr ⟨b1, q2, rfl⟩)
  have hpX : ∀ P, ((∃ e a2, P = D.α e a2) ∨ (∃ a1 q2, P = D.ξ a1 q2)) → IsPureType .X P := by
    rintro P (⟨e, a2, rfl⟩ | ⟨a1, q2, rfl⟩)
    · exact pure_α D e a2
    · exact pure_ξ D a1 q2
  have hpZ : ∀ P, ((∃ e b2, P = D.β e b2) ∨ (∃ b1 q2, P = D.ζ b1 q2)) → IsPureType .Z P := by
    rintro P (⟨e, b2, rfl⟩ | ⟨b1, q2, rfl⟩)
    · exact pure_β D e b2
    · exact pure_ζ D b1 q2
  have hcomm : ∀ P ∈ D.termSet, ∀ P' ∈ D.termSet, symp P P' = 0 := by
    intro P hP P' hP'
    rcases hcls P hP with hx | hz <;> rcases hcls P' hP' with hx' | hz'
    · exact symp_pureX (hpX P hx) (hpX P' hx')
    · exact hXZ P hP P' hP' hx hz'
    · rw [symp_comm]
      exact hXZ P' hP' P hP hx' hz
    · exact symp_pureZ (hpZ P hz) (hpZ P' hz')
  have hξmem : ∀ a1 q2, D.ξ a1 q2 ∈ D.termSet := fun a1 q2 => Or.inl (Or.inr ⟨(a1, q2), rfl⟩)
  have hζmem : ∀ b1 q2, D.ζ b1 q2 ∈ D.termSet := fun b1 q2 => Or.inr ⟨(b1, q2), rfl⟩
  have hsw : ∀ m ∈ D.switchSet, m ∈ D.termSet := fun m hm => Or.inl (Or.inl hm)
  have hξS0 : ∀ a1 q2, D.ξ a1 q2 ∈ D.S0 := by
    intro a1 q2
    unfold CSSCLData.ξ
    refine Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(a1, q2), rfl⟩))))
      (Submodule.sum_mem _ (fun b2 _ => Submodule.subset_span (Or.inr ⟨(a1, b2), rfl⟩)))
  have hζS0 : ∀ b1 q2, D.ζ b1 q2 ∈ D.S0 := by
    intro b1 q2
    unfold CSSCLData.ζ
    refine Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨(b1, q2), rfl⟩))))
      (Submodule.sum_mem _ (fun a2 _ => Submodule.subset_span (Or.inl (Or.inr ⟨(b1, a2), rfl⟩))))
  have hξsw : ∀ a1 q2, D.ξ a1 q2 ∈ codeSwitch D.S0 D.switchSet := fun a1 q2 =>
    Submodule.subset_span (Or.inr ⟨hξS0 a1 q2, fun m hm => hcomm _ (hξmem a1 q2) m (hsw m hm)⟩)
  have hζsw : ∀ b1 q2, D.ζ b1 q2 ∈ codeSwitch D.S0 D.switchSet := fun b1 q2 =>
    Submodule.subset_span (Or.inr ⟨hζS0 b1 q2, fun m hm => hcomm _ (hζmem b1 q2) m (hsw m hm)⟩)
  refine ⟨?_, ?_, fun e a2 => pure_α D e a2, fun a1 q2 => pure_ξ D a1 q2,
    fun e b2 => pure_β D e b2, fun b1 q2 => pure_ζ D b1 q2, hcomm, hξS0, hζS0, hξsw, hζsw,
    ?_, isotropic_span _ hcomm⟩
  · intro a1 q2 e b2
    rw [hD.2.2.2 e a1]
  · intro b1 q2 e a2
    rw [hD.2.2.1 e b1]
  · unfold CSSCLData.group
    rw [Submodule.span_le]
    rintro P ((hP | ⟨⟨a1, q2⟩, rfl⟩) | ⟨⟨b1, q2⟩, rfl⟩)
    · exact Submodule.subset_span (Or.inl hP)
    · exact hξsw a1 q2
    · exact hζsw b1 q2
