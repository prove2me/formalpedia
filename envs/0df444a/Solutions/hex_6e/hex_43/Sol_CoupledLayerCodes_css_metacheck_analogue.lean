-- Prove2me | solution 1 for CoupledLayerCodes.css_metacheck_analogue
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:34:16.89529+00:00
-- url     : https://prove2.me/submissions/cd3fbd03-b208-45b5-b966-7f0cb9f18fde

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

namespace P2M_6e4340b9

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma symp_add_right {Ω : Type*} (P R R' : Pauli Ω) :
    symp P (R + R') = symp P R + symp P R' := by
  unfold symp
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.add_apply, sym1_add_right]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  unfold symp
  simp [sym1_zero_right]

lemma symp_sum_right {Ω ι : Type*} (s : Finset ι) (P : Pauli Ω) (R : ι → Pauli Ω) :
    symp P (∑ i ∈ s, R i) = ∑ i ∈ s, symp P (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_right, ih]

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

lemma Xop_zero {Ω : Type*} : Xop (0 : Ω →₀ ZMod 2) = 0 := by
  ext q <;> simp [Xop_apply]

lemma Zop_zero {Ω : Type*} : Zop (0 : Ω →₀ ZMod 2) = 0 := by
  ext q <;> simp [Zop_apply]

lemma Xop_add {Ω : Type*} (u v : Ω →₀ ZMod 2) : Xop (u + v) = Xop u + Xop v := by
  ext q <;> simp [Xop_apply]

lemma Zop_add {Ω : Type*} (u v : Ω →₀ ZMod 2) : Zop (u + v) = Zop u + Zop v := by
  ext q <;> simp [Zop_apply]

lemma Xop_smul {Ω : Type*} (c : ZMod 2) (u : Ω →₀ ZMod 2) : Xop (c • u) = c • Xop u := by
  ext q <;> simp [Xop_apply]

lemma Zop_smul {Ω : Type*} (c : ZMod 2) (u : Ω →₀ ZMod 2) : Zop (c • u) = c • Zop u := by
  ext q <;> simp [Zop_apply]

lemma relabel_zero {X Y : Type*} (σ : X → Y) : relabel σ (0 : Pauli X) = 0 := by
  simp [relabel]

lemma relabel_add {X Y : Type*} (σ : X → Y) (P P' : Pauli X) :
    relabel σ (P + P') = relabel σ P + relabel σ P' := by
  simp [relabel, Finsupp.mapDomain_add]

lemma relabel_smul {X Y : Type*} (σ : X → Y) (c : ZMod 2) (P : Pauli X) :
    relabel σ (c • P) = c • relabel σ P := by
  simp [relabel, Finsupp.mapDomain_smul]

/-- The cone condition transferred along `lin`: the pairing is linear in the coefficient vector. -/
lemma dot_lin_transfer {I Ω Ω' E : Type*} (ε : E → Ω →₀ ZMod 2) (ε' : E → Ω' →₀ ZMod 2)
    (F : I → Ω →₀ ZMod 2) (F' : I → Ω' →₀ ZMod 2)
    (h : ∀ e b, dot (ε e) (F b) = dot (ε' e) (F' b)) (e : E) (ν : I →₀ ZMod 2) :
    dot (ε' e) (lin F' ν) = dot (ε e) (lin F ν) := by
  have hL : (dotL (ε' e)) ∘ₗ (lin F') = (dotL (ε e)) ∘ₗ (lin F) := by
    apply Finsupp.lhom_ext
    intro b c
    simp only [LinearMap.comp_apply, lin, Finsupp.linearCombination_single, map_smul]
    show c • dot (ε' e) (F' b) = c • dot (ε e) (F b)
    rw [h e b]
  have h2 := congrArg (fun L => L ν) hL
  simp only [LinearMap.comp_apply] at h2
  exact h2

end P2M_6e4340b9

open P2M_6e4340b9

theorem solution {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ ν : B1 →₀ ZMod 2, (∀ e, symp (Zop (lin D.C1.d ν)) (Xop (D.KX.ε e)) = 0) →
      ∀ a2, (∀ P ∈ D.switchSet, symp (D.layX a2 (Zop (lin D.KX.d' ν))) P = 0) ∧
        D.layX a2 (Zop (lin D.KX.d' ν)) ∈ codeSwitch D.S0 D.switchSet) ∧
    (∀ μ : A1 →₀ ZMod 2, (∀ e, symp (Xop (lin D.C1.δ μ)) (Zop (D.KZ.ε e)) = 0) →
      ∀ b2, (∀ P ∈ D.switchSet, symp (D.layZ b2 (Xop (lin D.KZ.δ' μ))) P = 0) ∧
        D.layZ b2 (Xop (lin D.KZ.δ' μ)) ∈ codeSwitch D.S0 D.switchSet) := by
  constructor
  · intro ν hν a2
    -- the X-cone condition gives commutation with the ancilla part of `α`
    have hcone : ∀ e, symp (Zop (lin D.KX.d' ν)) (Xop (D.KX.ε' e)) = 0 := by
      intro e
      rw [symp_Z_X, dot_comm', dot_lin_transfer D.KX.ε D.KX.ε' D.C1.d D.KX.d' hD.2.2.1 e ν,
        dot_comm', ← symp_Z_X]
      exact hν e
    have hcomm : ∀ P ∈ D.switchSet, symp (D.layX a2 (Zop (lin D.KX.d' ν))) P = 0 := by
      rintro P (⟨⟨e, a2'⟩, rfl⟩ | ⟨⟨e, b2⟩, rfl⟩)
      · simp only [CSSCLData.α]
        rw [symp_add_right, symp_sum_right,
          Finset.sum_eq_zero (fun q2 _ => by
            unfold CSSCLData.layX CSSCLData.lay1
            exact symp_relabel_disj _ _ (fun x y => by simp) _ _), add_zero]
        by_cases ha : a2 = a2'
        · subst ha
          unfold CSSCLData.layX
          rw [symp_relabel_inj _ (fun x y hxy => by simpa using hxy)]
          exact hcone e
        · unfold CSSCLData.layX
          exact symp_relabel_disj _ _ (fun x y => by simp [ha]) _ _
      · simp only [CSSCLData.β]
        rw [symp_add_right, symp_sum_right,
          Finset.sum_eq_zero (fun q2 _ => by
            unfold CSSCLData.layX CSSCLData.lay1
            exact symp_relabel_disj _ _ (fun x y => by simp) _ _), add_zero]
        unfold CSSCLData.layX CSSCLData.layZ
        exact symp_relabel_disj _ _ (fun x y => by simp) _ _
    have hS0 : ∀ ν' : B1 →₀ ZMod 2, D.layX a2 (Zop (lin D.KX.d' ν')) ∈ D.S0 := by
      intro ν'
      induction ν' using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, Zop_zero]
        unfold CSSCLData.layX
        rw [relabel_zero]
        exact Submodule.zero_mem _
      | add f g hf hg =>
        rw [map_add, Zop_add]
        unfold CSSCLData.layX at hf hg ⊢
        rw [relabel_add]
        exact Submodule.add_mem _ hf hg
      | single b c =>
        rw [show lin D.KX.d' (Finsupp.single b c) = c • D.KX.d' b by
          simp [lin, Finsupp.linearCombination_single], Zop_smul]
        unfold CSSCLData.layX
        rw [relabel_smul]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Or.inl (Or.inr ⟨(b, a2), rfl⟩)
    exact ⟨hcomm, Submodule.subset_span (Or.inr ⟨hS0 _, hcomm⟩)⟩
  · intro μ hμ b2
    have hcone : ∀ e, symp (Xop (lin D.KZ.δ' μ)) (Zop (D.KZ.ε' e)) = 0 := by
      intro e
      rw [symp_X_Z, dot_comm', dot_lin_transfer D.KZ.ε D.KZ.ε' D.C1.δ D.KZ.δ' hD.2.2.2 e μ,
        dot_comm', ← symp_X_Z]
      exact hμ e
    have hcomm : ∀ P ∈ D.switchSet, symp (D.layZ b2 (Xop (lin D.KZ.δ' μ))) P = 0 := by
      rintro P (⟨⟨e, a2⟩, rfl⟩ | ⟨⟨e, b2'⟩, rfl⟩)
      · simp only [CSSCLData.α]
        rw [symp_add_right, symp_sum_right,
          Finset.sum_eq_zero (fun q2 _ => by
            unfold CSSCLData.layZ CSSCLData.lay1
            exact symp_relabel_disj _ _ (fun x y => by simp) _ _), add_zero]
        unfold CSSCLData.layX CSSCLData.layZ
        exact symp_relabel_disj _ _ (fun x y => by simp) _ _
      · simp only [CSSCLData.β]
        rw [symp_add_right, symp_sum_right,
          Finset.sum_eq_zero (fun q2 _ => by
            unfold CSSCLData.layZ CSSCLData.lay1
            exact symp_relabel_disj _ _ (fun x y => by simp) _ _), add_zero]
        by_cases hb : b2 = b2'
        · subst hb
          unfold CSSCLData.layZ
          rw [symp_relabel_inj _ (fun x y hxy => by simpa using hxy)]
          exact hcone e
        · unfold CSSCLData.layZ
          exact symp_relabel_disj _ _ (fun x y => by simp [hb]) _ _
    have hS0 : ∀ μ' : A1 →₀ ZMod 2, D.layZ b2 (Xop (lin D.KZ.δ' μ')) ∈ D.S0 := by
      intro μ'
      induction μ' using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, Xop_zero]
        unfold CSSCLData.layZ
        rw [relabel_zero]
        exact Submodule.zero_mem _
      | add f g hf hg =>
        rw [map_add, Xop_add]
        unfold CSSCLData.layZ at hf hg ⊢
        rw [relabel_add]
        exact Submodule.add_mem _ hf hg
      | single a c =>
        rw [show lin D.KZ.δ' (Finsupp.single a c) = c • D.KZ.δ' a by
          simp [lin, Finsupp.linearCombination_single], Xop_smul]
        unfold CSSCLData.layZ
        rw [relabel_smul]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Or.inr ⟨(a, b2), rfl⟩
    exact ⟨hcomm, Submodule.subset_span (Or.inr ⟨hS0 _, hcomm⟩)⟩
