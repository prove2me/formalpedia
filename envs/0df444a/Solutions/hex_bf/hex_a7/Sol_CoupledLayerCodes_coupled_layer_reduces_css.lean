-- Prove2me | solution 1 for CoupledLayerCodes.coupled_layer_reduces_css
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:45:45.131815+00:00
-- url     : https://prove2.me/submissions/d7855f0a-816c-4edc-ac2c-11252399a3d4

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

open CoupledLayerCodes

namespace P2M_bfa702b1

/-! ### The symplectic form on pure-type operators -/

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  unfold symp
  simp [sym1_zero_right]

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

lemma symp_X_X {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Xop u) (Xop v) = 0 := by
  unfold Xop
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma symp_Z_Z {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Zop u) (Zop v) = 0 := by
  unfold Zop
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma support_Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : (Xop v).support = v.support := by
  ext q
  simp [Finsupp.mem_support_iff, Xop_apply]

lemma support_Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : (Zop v).support = v.support := by
  ext q
  simp [Finsupp.mem_support_iff, Zop_apply]

/-! ### Relabelling -/

lemma relabel_add {X Y : Type*} (σ : X → Y) (P P' : Pauli X) :
    relabel σ (P + P') = relabel σ P + relabel σ P' :=
  Finsupp.mapDomain_add

lemma relabel_sum {X Y ι : Type*} (σ : X → Y) (s : Finset ι) (P : ι → Pauli X) :
    relabel σ (∑ i ∈ s, P i) = ∑ i ∈ s, relabel σ (P i) :=
  Finsupp.mapDomain_finsetSum

lemma relabel_comp {X Y Z : Type*} (σ : Y → Z) (τ : X → Y) (P : Pauli X) :
    relabel σ (relabel τ P) = relabel (σ ∘ τ) P :=
  Finsupp.mapDomain_comp.symm

lemma relabel_zero {X Y : Type*} (σ : X → Y) : relabel σ (0 : Pauli X) = 0 :=
  Finsupp.mapDomain_zero

/-! ### The coupled-layer data of a CSS instance -/

section Inst

variable {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type} (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz)

lemma toCL_Γ_inl_a (a2 : A2) (a1 : A1) : D.toCL.Γ (Sum.inl a2) (Sum.inl (Sum.inl a1)) = 0 := rfl

lemma toCL_Γ_inr_b (b2 : B2) (b1 : B1) : D.toCL.Γ (Sum.inr b2) (Sum.inl (Sum.inr b1)) = 0 := rfl

lemma toCL_nbr (q2 : Q2) :
    D.toCL.nbr q2 = (D.C2.δT q2).support.disjSum (D.C2.dT q2).support := rfl

/-- The inverse identification of qubits. -/
def invQ : D.Qubit → D.toCL.Qubit
  | .inl p => .inl p
  | .inr (.inl (x, a2)) => .inr ⟨.inl a2, x⟩
  | .inr (.inr (x, b2)) => .inr ⟨.inr b2, x⟩

lemma toCLQubit_bijective : Function.Bijective D.toCLQubit := by
  refine Function.bijective_iff_has_inverse.mpr ⟨invQ D, ?_, ?_⟩
  · rintro (p | ⟨(a2 | b2), x⟩) <;> rfl
  · rintro (p | ⟨x, a2⟩ | ⟨x, b2⟩) <;> rfl

lemma toCL_commPres (hD : D.IsValid) (s : A2 ⊕ B2) :
    IsCommPreserving (Sum.elim D.toCL.h (D.toCL.e s)) (D.toCL.Γ s) := by
  obtain ⟨hC1, -, hKX, hKZ⟩ := hD
  rcases s with a2 | b2
  · rintro ((a | b) | e) ((a' | b') | e')
    · change symp (0 : Pauli Qx) 0 = symp (Xop (D.C1.δ a)) (Xop (D.C1.δ a'))
      rw [symp_zero_left, symp_X_X]
    · change symp (0 : Pauli Qx) (Zop (D.KX.d' b')) = symp (Xop (D.C1.δ a)) (Zop (D.C1.d b'))
      rw [symp_zero_left, symp_X_Z, hC1.2.2]
    · change symp (0 : Pauli Qx) (Xop (D.KX.ε' e')) = symp (Xop (D.C1.δ a)) (Xop (D.KX.ε e'))
      rw [symp_zero_left, symp_X_X]
    · change symp (Zop (D.KX.d' b)) (0 : Pauli Qx) = symp (Zop (D.C1.d b)) (Xop (D.C1.δ a'))
      rw [symp_zero_right, symp_Z_X, dot_comm', hC1.2.2]
    · change symp (Zop (D.KX.d' b)) (Zop (D.KX.d' b')) = symp (Zop (D.C1.d b)) (Zop (D.C1.d b'))
      rw [symp_Z_Z, symp_Z_Z]
    · change symp (Zop (D.KX.d' b)) (Xop (D.KX.ε' e')) = symp (Zop (D.C1.d b)) (Xop (D.KX.ε e'))
      rw [symp_Z_X, symp_Z_X]
      exact (dot_comm' _ _).trans ((hKX e' b).symm.trans (dot_comm' _ _))
    · change symp (Xop (D.KX.ε' e)) (0 : Pauli Qx) = symp (Xop (D.KX.ε e)) (Xop (D.C1.δ a'))
      rw [symp_zero_right, symp_X_X]
    · change symp (Xop (D.KX.ε' e)) (Zop (D.KX.d' b')) = symp (Xop (D.KX.ε e)) (Zop (D.C1.d b'))
      rw [symp_X_Z, symp_X_Z]
      exact (hKX e b').symm
    · change symp (Xop (D.KX.ε' e)) (Xop (D.KX.ε' e')) = symp (Xop (D.KX.ε e)) (Xop (D.KX.ε e'))
      rw [symp_X_X, symp_X_X]
  · rintro ((a | b) | e) ((a' | b') | e')
    · change symp (Xop (D.KZ.δ' a)) (Xop (D.KZ.δ' a')) = symp (Xop (D.C1.δ a)) (Xop (D.C1.δ a'))
      rw [symp_X_X, symp_X_X]
    · change symp (Xop (D.KZ.δ' a)) (0 : Pauli Qz) = symp (Xop (D.C1.δ a)) (Zop (D.C1.d b'))
      rw [symp_zero_right, symp_X_Z, hC1.2.2]
    · change symp (Xop (D.KZ.δ' a)) (Zop (D.KZ.ε' e')) = symp (Xop (D.C1.δ a)) (Zop (D.KZ.ε e'))
      rw [symp_X_Z, symp_X_Z]
      exact (dot_comm' _ _).trans ((hKZ e' a).symm.trans (dot_comm' _ _))
    · change symp (0 : Pauli Qz) (Xop (D.KZ.δ' a')) = symp (Zop (D.C1.d b)) (Xop (D.C1.δ a'))
      rw [symp_zero_left, symp_Z_X, dot_comm', hC1.2.2]
    · change symp (0 : Pauli Qz) 0 = symp (Zop (D.C1.d b)) (Zop (D.C1.d b'))
      rw [symp_zero_left, symp_Z_Z]
    · change symp (0 : Pauli Qz) (Zop (D.KZ.ε' e')) = symp (Zop (D.C1.d b)) (Zop (D.KZ.ε e'))
      rw [symp_zero_left, symp_Z_Z]
    · change symp (Zop (D.KZ.ε' e)) (Xop (D.KZ.δ' a')) = symp (Zop (D.KZ.ε e)) (Xop (D.C1.δ a'))
      rw [symp_Z_X, symp_Z_X]
      exact (hKZ e a').symm
    · change symp (Zop (D.KZ.ε' e)) (0 : Pauli Qz) = symp (Zop (D.KZ.ε e)) (Zop (D.C1.d b'))
      rw [symp_zero_right, symp_Z_Z]
    · change symp (Zop (D.KZ.ε' e)) (Zop (D.KZ.ε' e')) = symp (Zop (D.KZ.ε e)) (Zop (D.KZ.ε e'))
      rw [symp_Z_Z, symp_Z_Z]

lemma toCL_isValid (hD : D.IsValid) : D.toCL.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, toCL_commPres D hD, ?_⟩
  · rintro (a | b) (a' | b')
    · exact symp_X_X (D.C1.δ a) (D.C1.δ a')
    · exact (symp_X_Z (D.C1.δ a) (D.C1.d b')).trans (hD.1.2.2 a b')
    · exact (symp_Z_X (D.C1.d b) (D.C1.δ a')).trans ((dot_comm' _ _).trans (hD.1.2.2 a' b))
    · exact symp_Z_Z (D.C1.d b) (D.C1.d b')
  · rintro (a | b) (a' | b')
    · exact symp_X_X (D.C2.δ a) (D.C2.δ a')
    · exact (symp_X_Z (D.C2.δ a) (D.C2.d b')).trans (hD.2.1.2.2 a b')
    · exact (symp_Z_X (D.C2.d b) (D.C2.δ a')).trans ((dot_comm' _ _).trans (hD.2.1.2.2 a' b))
    · exact symp_Z_Z (D.C2.d b) (D.C2.d b')
  · rintro (a2 | b2)
    · exact ⟨D.C2.δ a2, rfl⟩
    · exact ⟨D.C2.d b2, rfl⟩
  · rintro (a2 | b2) i
    · exact ⟨D.KX.ε i, rfl⟩
    · exact ⟨D.KZ.ε i, rfl⟩
  · intro q s
    rcases s with a2 | b2
    · show Sum.inl a2 ∈ (D.C2.δT q).support.disjSum (D.C2.dT q).support ↔
        q ∈ (Xop (D.C2.δ a2)).support
      rw [Finset.inl_mem_disjSum, support_Xop, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
        hD.2.1.1 q a2]
    · show Sum.inr b2 ∈ (D.C2.δT q).support.disjSum (D.C2.dT q).support ↔
        q ∈ (Zop (D.C2.d b2)).support
      rw [Finset.inr_mem_disjSum, support_Zop, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
        hD.2.1.2.1 q b2]

lemma relabel_hSwitch_X (e : Ex) (a2 : A2) :
    relabel D.toCLQubit (D.toCL.hSwitch (Sum.inl a2) e) = D.α e a2 := by
  have hf : (D.toCL.f (Sum.inl a2)).support = (D.C2.δ a2).support := support_Xop _
  unfold CLData.hSwitch CLData.aux CLData.lay CSSCLData.α CSSCLData.layX CSSCLData.lay1
  rw [relabel_add, relabel_sum, relabel_comp, hf]
  simp only [relabel_comp]
  rfl

lemma relabel_hSwitch_Z (e : Ez) (b2 : B2) :
    relabel D.toCLQubit (D.toCL.hSwitch (Sum.inr b2) e) = D.β e b2 := by
  have hf : (D.toCL.f (Sum.inr b2)).support = (D.C2.d b2).support := support_Zop _
  unfold CLData.hSwitch CLData.aux CLData.lay CSSCLData.β CSSCLData.layZ CSSCLData.lay1
  rw [relabel_add, relabel_sum, relabel_comp, hf]
  simp only [relabel_comp]
  rfl

lemma relabel_hKeep_X (a1 : A1) (q2 : Q2) :
    relabel D.toCLQubit (D.toCL.hKeep (Sum.inl a1) q2) = D.ξ a1 q2 := by
  unfold CLData.hKeep CLData.aux CLData.lay CSSCLData.ξ CSSCLData.layZ CSSCLData.lay1
  rw [relabel_add, relabel_sum, relabel_comp, toCL_nbr, Finset.sum_disjSum]
  simp only [relabel_comp, toCL_Γ_inl_a, relabel_zero, Finset.sum_const_zero, zero_add]
  rfl

lemma relabel_hKeep_Z (b1 : B1) (q2 : Q2) :
    relabel D.toCLQubit (D.toCL.hKeep (Sum.inr b1) q2) = D.ζ b1 q2 := by
  unfold CLData.hKeep CLData.aux CLData.lay CSSCLData.ζ CSSCLData.layX CSSCLData.lay1
  rw [relabel_add, relabel_sum, relabel_comp, toCL_nbr, Finset.sum_disjSum]
  simp only [relabel_comp, toCL_Γ_inr_b, relabel_zero, Finset.sum_const_zero, add_zero]
  rfl

end Inst

end P2M_bfa702b1

open P2M_bfa702b1

theorem solution {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    D.toCL.IsValid ∧ Function.Bijective D.toCLQubit ∧
    (∀ (e : Ex) a2, relabel D.toCLQubit (D.toCL.hSwitch (Sum.inl a2) e) = D.α e a2) ∧
    (∀ (e : Ez) b2, relabel D.toCLQubit (D.toCL.hSwitch (Sum.inr b2) e) = D.β e b2) ∧
    (∀ a1 q2, relabel D.toCLQubit (D.toCL.hKeep (Sum.inl a1) q2) = D.ξ a1 q2) ∧
    (∀ b1 q2, relabel D.toCLQubit (D.toCL.hKeep (Sum.inr b1) q2) = D.ζ b1 q2) ∧
    Submodule.map (relabelL D.toCLQubit) D.toCL.group = D.group := by
  refine ⟨toCL_isValid D hD, toCLQubit_bijective D, relabel_hSwitch_X D, relabel_hSwitch_Z D,
    relabel_hKeep_X D, relabel_hKeep_Z D, ?_⟩
  unfold CLData.group CSSCLData.group
  rw [Submodule.map_span]
  congr 1
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨s, i, rfl⟩ | ⟨⟨t, q2⟩, rfl⟩
    · rcases s with a2 | b2
      · exact Or.inl (Or.inl (Or.inl ⟨(i, a2), (relabel_hSwitch_X D i a2).symm⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(i, b2), (relabel_hSwitch_Z D i b2).symm⟩))
    · rcases t with a1 | b1
      · exact Or.inl (Or.inr ⟨(a1, q2), (relabel_hKeep_X D a1 q2).symm⟩)
      · exact Or.inr ⟨(b1, q2), (relabel_hKeep_Z D b1 q2).symm⟩
  · rintro (((⟨⟨e, a2⟩, rfl⟩ | ⟨⟨e, b2⟩, rfl⟩) | ⟨⟨a1, q2⟩, rfl⟩) | ⟨⟨b1, q2⟩, rfl⟩)
    · exact ⟨D.toCL.hSwitch (Sum.inl a2) e, Or.inl ⟨Sum.inl a2, e, rfl⟩,
        relabel_hSwitch_X D e a2⟩
    · exact ⟨D.toCL.hSwitch (Sum.inr b2) e, Or.inl ⟨Sum.inr b2, e, rfl⟩,
        relabel_hSwitch_Z D e b2⟩
    · exact ⟨D.toCL.hKeep (Sum.inl a1) q2, Or.inr ⟨(Sum.inl a1, q2), rfl⟩,
        relabel_hKeep_X D a1 q2⟩
    · exact ⟨D.toCL.hKeep (Sum.inr b1) q2, Or.inr ⟨(Sum.inr b1, q2), rfl⟩,
        relabel_hKeep_Z D b1 q2⟩
