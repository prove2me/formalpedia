-- Prove2me | solution 1 for CoupledLayerCodes.cone_gamma_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:57:10.381674+00:00
-- url     : https://prove2.me/submissions/cf68f646-9d4d-4326-a2c4-b839ed840b29

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

namespace P2M_99f4e7cf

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

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  simp [symp, sym1]

/-- read off the X-part of a Pauli operator -/
noncomputable def readX {Ω : Type*} (P : Pauli Ω) : Ω →₀ ZMod 2 := Finsupp.mapRange Prod.fst Prod.fst_zero P

/-- read off the Z-part of a Pauli operator -/
noncomputable def readZ {Ω : Type*} (P : Pauli Ω) : Ω →₀ ZMod 2 := Finsupp.mapRange Prod.snd Prod.snd_zero P

lemma readX_Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : readX (Xop v) = v := by
  ext q; simp [readX, Xop_apply]

lemma readZ_Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : readZ (Zop v) = v := by
  ext q; simp [readZ, Zop_apply]

lemma Xop_readX {Ω : Type*} {P : Pauli Ω} (h : IsPureType PauliType.X P) : Xop (readX P) = P := by
  obtain ⟨v, rfl⟩ := h
  exact congrArg Xop (readX_Xop v)

lemma Zop_readZ {Ω : Type*} {P : Pauli Ω} (h : IsPureType PauliType.Z P) : Zop (readZ P) = P := by
  obtain ⟨v, rfl⟩ := h
  exact congrArg Zop (readZ_Zop v)

lemma isPure_Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : IsPureType PauliType.X (Xop v) := ⟨v, rfl⟩

lemma isPure_Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : IsPureType PauliType.Z (Zop v) := ⟨v, rfl⟩

variable {A Q B E Qx : Type*}

lemma coneGamma_isXGamma (C : CSSCode A Q B) (hC : C.IsValid) (ε : E → Q →₀ ZMod 2)
    (ε' : E → Qx →₀ ZMod 2) (d' : B → Qx →₀ ZMod 2)
    (h : ∀ e b, dot (ε e) (C.d b) = dot (ε' e) (d' b)) :
    IsXGamma C ε (coneGamma (A := A) ε' d') := by
  refine ⟨fun e => isPure_Xop _, fun b => isPure_Zop _, fun a => rfl, ?_⟩
  rintro (e | b | a) (e' | b' | a') <;>
    simp only [coneGamma, xExcGens, Sum.elim_inl, Sum.elim_inr, symp_X_X, symp_Z_Z, symp_X_Z,
      symp_Z_X, symp_zero_left, symp_zero_right]
  · exact (h e b').symm
  · rw [dot_comm' (d' b), dot_comm' (C.d b)]; exact (h e' b).symm
  · rw [dot_comm', hC.2.2]
  · rw [hC.2.2]

lemma isXGamma_read (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2) {Γ : E ⊕ B ⊕ A → Pauli Qx}
    (hΓ : IsXGamma C ε Γ) :
    coneGamma (A := A) (fun e => readX (Γ (Sum.inl e))) (fun b => readZ (Γ (Sum.inr (Sum.inl b))))
      = Γ := by
  funext i
  rcases i with e | b | a
  · exact Xop_readX (hΓ.1 e)
  · exact Zop_readZ (hΓ.2.1 b)
  · exact (hΓ.2.2.1 a).symm

lemma isXGamma_cone (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2) {Γ : E ⊕ B ⊕ A → Pauli Qx}
    (hΓ : IsXGamma C ε Γ) (e : E) (b : B) :
    dot (ε e) (C.d b) = dot (readX (Γ (Sum.inl e))) (readZ (Γ (Sum.inr (Sum.inl b)))) := by
  have h := hΓ.2.2.2 (Sum.inl e) (Sum.inr (Sum.inl b))
  rw [← Xop_readX (hΓ.1 e), ← Zop_readZ (hΓ.2.1 b)] at h
  simp only [xExcGens, Sum.elim_inl, Sum.elim_inr, symp_X_Z] at h
  exact h.symm

lemma coneGammaGen_isXGammaGen (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2)
    (ε' : E → Qx →₀ ZMod 2) (d' : B → Qx →₀ ZMod 2) (δ' : A → Qx →₀ ZMod 2)
    (h1 : ∀ e b, dot (ε e) (C.d b) = dot (ε' e) (d' b))
    (h2 : ∀ a b, dot (C.δ a) (C.d b) = dot (δ' a) (d' b)) :
    IsXGammaGen C ε (coneGammaGen ε' d' δ') := by
  refine ⟨fun e => isPure_Xop _, fun b => isPure_Zop _, fun a => isPure_Xop _, ?_⟩
  rintro (e | b | a) (e' | b' | a') <;>
    simp only [coneGammaGen, xExcGens, Sum.elim_inl, Sum.elim_inr, symp_X_X, symp_Z_Z, symp_X_Z,
      symp_Z_X]
  · exact (h1 e b').symm
  · rw [dot_comm' (d' b), dot_comm' (C.d b)]; exact (h1 e' b).symm
  · rw [dot_comm' (d' b), dot_comm' (C.d b)]; exact (h2 a' b).symm
  · exact (h2 a b').symm

lemma isXGammaGen_read (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2) {Γ : E ⊕ B ⊕ A → Pauli Qx}
    (hΓ : IsXGammaGen C ε Γ) :
    coneGammaGen (fun e => readX (Γ (Sum.inl e))) (fun b => readZ (Γ (Sum.inr (Sum.inl b))))
      (fun a => readX (Γ (Sum.inr (Sum.inr a)))) = Γ := by
  funext i
  rcases i with e | b | a
  · exact Xop_readX (hΓ.1 e)
  · exact Zop_readZ (hΓ.2.1 b)
  · exact Xop_readX (hΓ.2.2.1 a)

lemma isXGammaGen_cone1 (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2) {Γ : E ⊕ B ⊕ A → Pauli Qx}
    (hΓ : IsXGammaGen C ε Γ) (e : E) (b : B) :
    dot (ε e) (C.d b) = dot (readX (Γ (Sum.inl e))) (readZ (Γ (Sum.inr (Sum.inl b)))) := by
  have h := hΓ.2.2.2 (Sum.inl e) (Sum.inr (Sum.inl b))
  rw [← Xop_readX (hΓ.1 e), ← Zop_readZ (hΓ.2.1 b)] at h
  simp only [xExcGens, Sum.elim_inl, Sum.elim_inr, symp_X_Z] at h
  exact h.symm

lemma isXGammaGen_cone2 (C : CSSCode A Q B) (ε : E → Q →₀ ZMod 2) {Γ : E ⊕ B ⊕ A → Pauli Qx}
    (hΓ : IsXGammaGen C ε Γ) (a : A) (b : B) :
    dot (C.δ a) (C.d b) =
      dot (readX (Γ (Sum.inr (Sum.inr a)))) (readZ (Γ (Sum.inr (Sum.inl b)))) := by
  have h := hΓ.2.2.2 (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b))
  rw [← Xop_readX (hΓ.2.2.1 a), ← Zop_readZ (hΓ.2.1 b)] at h
  simp only [xExcGens, Sum.elim_inl, Sum.elim_inr, symp_X_Z] at h
  exact h.symm

end P2M_99f4e7cf

open P2M_99f4e7cf

theorem solution {A Q B E Qx : Type*} (C : CSSCode A Q B) (hC : C.IsValid)
    (ε : E → Q →₀ ZMod 2) :
    (∃ Φ : {p : (E → Qx →₀ ZMod 2) × (B → Qx →₀ ZMod 2) //
          ∀ e b, dot (ε e) (C.d b) = dot (p.1 e) (p.2 b)} ≃
        {Γ : E ⊕ B ⊕ A → Pauli Qx // IsXGamma C ε Γ},
      ∀ p, (Φ p).1 = coneGamma (A := A) p.1.1 p.1.2) ∧
    (∃ Ψ : {p : (E → Qx →₀ ZMod 2) × (B → Qx →₀ ZMod 2) × (A → Qx →₀ ZMod 2) //
          (∀ e b, dot (ε e) (C.d b) = dot (p.1 e) (p.2.1 b)) ∧
            ∀ a b, dot (C.δ a) (C.d b) = dot (p.2.2 a) (p.2.1 b)} ≃
        {Γ : E ⊕ B ⊕ A → Pauli Qx // IsXGammaGen C ε Γ},
      ∀ p, (Ψ p).1 = coneGammaGen p.1.1 p.1.2.1 p.1.2.2) := by
  constructor
  · refine ⟨{ toFun := fun p => ⟨coneGamma (A := A) p.1.1 p.1.2,
                coneGamma_isXGamma C hC ε p.1.1 p.1.2 p.2⟩
              invFun := fun Γ => ⟨(fun e => readX (Γ.1 (Sum.inl e)),
                fun b => readZ (Γ.1 (Sum.inr (Sum.inl b)))), isXGamma_cone C ε Γ.2⟩
              left_inv := ?_
              right_inv := ?_ }, fun p => rfl⟩
    · rintro ⟨⟨ε', d'⟩, hp⟩
      apply Subtype.ext
      simp only [coneGamma, Sum.elim_inl, Sum.elim_inr, readX_Xop, readZ_Zop]
    · rintro ⟨Γ, hΓ⟩
      apply Subtype.ext
      exact isXGamma_read C ε hΓ
  · refine ⟨{ toFun := fun p => ⟨coneGammaGen p.1.1 p.1.2.1 p.1.2.2,
                coneGammaGen_isXGammaGen C ε p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2⟩
              invFun := fun Γ => ⟨(fun e => readX (Γ.1 (Sum.inl e)),
                fun b => readZ (Γ.1 (Sum.inr (Sum.inl b))),
                fun a => readX (Γ.1 (Sum.inr (Sum.inr a)))),
                isXGammaGen_cone1 C ε Γ.2, isXGammaGen_cone2 C ε Γ.2⟩
              left_inv := ?_
              right_inv := ?_ }, fun p => rfl⟩
    · rintro ⟨⟨ε', d', δ'⟩, hp⟩
      apply Subtype.ext
      simp only [coneGammaGen, Sum.elim_inl, Sum.elim_inr, readX_Xop, readZ_Zop]
    · rintro ⟨Γ, hΓ⟩
      apply Subtype.ext
      exact isXGammaGen_read C ε hΓ
