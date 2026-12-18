-- Prove2me | solution 1 for AutLimits.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:29.421077+00:00
-- url     : https://prove2.me/submissions/2b8ebc88-dea5-49b5-8a3f-e03bb4084c0f

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Theorems.hex_56.hex_dd.Thm_AutLimits_lemma_2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise

namespace AL3

open AutLimits

section Mats

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma permMat_mulVec (π : Equiv.Perm Q) (u : BVec Q) :
    permMat π *ᵥ u = fun p => u (Sum.map π.symm π.symm p) := by
  ext p
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map π.symm π.symm p)]
  · rw [if_pos (by rcases p with i | i <;> simp), one_mul]
  · intro q _ hq
    rw [if_neg, zero_mul]
    intro h; apply hq; rw [h]; rcases q with i | i <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma localMat_mulVec (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (p : Q ⊕ Q) :
    (localMat V *ᵥ u) p = V (qubitOf p) (bitType p) 0 * u (Sum.inl (qubitOf p)) +
      V (qubitOf p) (bitType p) 1 * u (Sum.inr (qubitOf p)) := by
  simp only [localMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single (qubitOf p), Finset.sum_eq_single (qubitOf p)]
  · simp [qubitOf, bitType]
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mat_ext (A B : BMat Q) (h : ∀ u : BVec Q, A *ᵥ u = B *ᵥ u) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  simp only [Matrix.toLin'_apply]
  exact h u

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  simp only [permMat, Matrix.of_apply, Matrix.one_apply, Equiv.Perm.coe_one, Sum.map_id_id, id]

lemma permMat_mul (σ τ : Equiv.Perm Q) : permMat σ * permMat τ = permMat (σ * τ) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, permMat_mulVec, permMat_mulVec, permMat_mulVec]
  funext p
  rcases p with i | i <;> simp [Equiv.Perm.mul_def]

lemma localMat_mul (A B : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat A * localMat B = localMat (fun i => A i * B i) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec]
  funext p
  rw [localMat_mulVec, localMat_mulVec, localMat_mulVec, localMat_mulVec]
  rcases p with i | i <;>
    simp only [qubitOf, bitType, Sum.elim_inl, Sum.elim_inr, id, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  apply mat_ext
  intro u
  rw [Matrix.one_mulVec]
  funext p
  rw [localMat_mulVec]
  rcases p with i | i
  · show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl i) +
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr i) = u (Sum.inl i)
    simp
  · show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl i) +
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr i) = u (Sum.inr i)
    simp

lemma localMat_perm_comm (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) (τ : Equiv.Perm Q) :
    localMat (fun _ => W) * permMat τ = permMat τ * localMat (fun _ => W) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext p
  rw [localMat_mulVec, permMat_mulVec, permMat_mulVec]
  beta_reduce
  rw [localMat_mulVec]
  rcases p with i | i <;> rfl

lemma cH_sq : cH * cH = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cH, Matrix.mul_apply, Fin.sum_univ_two]

lemma gl_det (W : GL (Fin 2) (ZMod 2)) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 -
      (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  have h := congrArg Matrix.det (Units.mul_inv W)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hne : (W : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [Matrix.det_fin_two] at hne
  have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact key _ hne

end Mats

/-! ### Preservation lemmas -/

section Pres

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma pres_apply (C : StabilizerCode Q k) (M : BMat Q) (hP : Preserves C M) (v : BVec Q)
    (hv : v ∈ C.space) : M *ᵥ v ∈ C.space := by
  have : M *ᵥ v ∈ C.space.map (Matrix.toLin' M) := ⟨v, hv, rfl⟩
  rwa [hP] at this

lemma pres_of_linv (C : StabilizerCode Q k) (M M' : BMat Q) (h : M' * M = 1)
    (hin : ∀ v ∈ C.space, M *ᵥ v ∈ C.space) : Preserves C M := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro u w huw
    simp only [Matrix.toLin'_apply] at huw
    have := congrArg (fun x => M' *ᵥ x) huw
    simpa [Matrix.mulVec_mulVec, h] using this
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    exact hin v hv
  · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.space)).symm

lemma pres_inv (C : StabilizerCode Q k) (M M' : BMat Q) (hP : Preserves C M) (h1 : M' * M = 1)
    (h2 : M * M' = 1) : Preserves C M' := by
  apply pres_of_linv C M' M h2
  intro w hw
  rw [← hP] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact hv

lemma pres_mul (C : StabilizerCode Q k) (A B : BMat Q) (hA : Preserves C A) (hB : Preserves C B) :
    Preserves C (A * B) := by
  unfold Preserves at *
  rw [Matrix.toLin'_mul, Submodule.map_comp, hB, hA]

end Pres

/-! ### CSS codes -/

section CSS

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- `(x | 0)`. -/
def embX (x : Q → ZMod 2) : BVec Q := Sum.elim x 0
/-- `(0 | z)`. -/
def embZ (z : Q → ZMod 2) : BVec Q := Sum.elim 0 z

lemma embX_mem (C : CSSCode Q k) (x : Q → ZMod 2) (hx : x ∈ C.cx) : embX x ∈ C.space := by
  rw [C.space_eq]
  refine ⟨hx, ?_⟩
  have : zPart (embX x) = 0 := by funext i; rfl
  rw [this]; exact Submodule.zero_mem _

lemma embZ_mem (C : CSSCode Q k) (z : Q → ZMod 2) (hz : z ∈ C.cz) : embZ z ∈ C.space := by
  rw [C.space_eq]
  refine ⟨?_, hz⟩
  have : xPart (embZ z) = 0 := by funext i; rfl
  rw [this]; exact Submodule.zero_mem _

lemma pl_apply (π : Equiv.Perm Q) (W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q)
    (p : Q ⊕ Q) : ((permMat π * localMat W) *ᵥ v) p =
      W (π.symm (qubitOf p)) (bitType p) 0 * v (Sum.inl (π.symm (qubitOf p))) +
      W (π.symm (qubitOf p)) (bitType p) 1 * v (Sum.inr (π.symm (qubitOf p))) := by
  rw [← Matrix.mulVec_mulVec, permMat_mulVec]
  beta_reduce
  rw [localMat_mulVec]
  rcases p with i | i <;> rfl

lemma permVec_apply (π : Equiv.Perm Q) (x : Q → ZMod 2) (i : Q) :
    permVec π x i = x (π.symm i) := rfl

lemma pres_diag (W : GL (Fin 2) (ZMod 2)) (hW : IsPreserving1 W) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = 1 ∧ (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 1 := by
  have h := gl_det W
  unfold IsPreserving1 at hW
  rw [mul_comm ((W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1), hW, sub_zero] at h
  have key : ∀ a d : ZMod 2, a * d = 1 → a = 1 ∧ d = 1 := by decide
  exact key _ _ h

lemma exch_diag (W : GL (Fin 2) (ZMod 2)) (hW : IsExchange1 W) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 0 := by
  have h := gl_det W
  rw [hW.1, hW.2] at h
  have key : ∀ x : ZMod 2, x - 1 * 1 = 1 → x = 0 := by decide
  exact key _ h

lemma not_exch_iff (W : GL (Fin 2) (ZMod 2)) : ¬ IsExchange1 W ↔ IsPreserving1 W := by
  unfold IsExchange1 IsPreserving1
  have key : ∀ b c : ZMod 2, ¬(b = 1 ∧ c = 1) ↔ b * c = 0 := by decide
  exact key _ _

lemma perm_pres (C : CSSCode Q k) (π : Equiv.Perm Q) (hx : ∀ x ∈ C.cx, permVec π x ∈ C.cx)
    (hz : ∀ z ∈ C.cz, permVec π z ∈ C.cz) : Preserves C.toStabilizerCode (permMat π) := by
  apply pres_of_linv _ _ (permMat π⁻¹) (by rw [permMat_mul, inv_mul_cancel, permMat_one])
  intro v hv
  rw [C.space_eq] at hv ⊢
  have e1 : xPart (permMat π *ᵥ v) = permVec π (xPart v) := by
    funext i; rw [permMat_mulVec]; rfl
  have e2 : zPart (permMat π *ᵥ v) = permVec π (zPart v) := by
    funext i; rw [permMat_mulVec]; rfl
  rw [e1, e2]
  exact ⟨hx _ hv.1, hz _ hv.2⟩

lemma perm_both (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (hx : ∀ x ∈ C.cx, permVec π x ∈ C.cx)
    (hz : ∀ z ∈ C.cz, permVec π z ∈ C.cz) :
    Preserves C.toStabilizerCode (permMat π) ∧ Preserves C.toStabilizerCode (autMat 1 V) := by
  have hp := perm_pres C π hx hz
  have hpi := pres_inv _ _ (permMat π⁻¹) hp (by rw [permMat_mul, inv_mul_cancel, permMat_one])
    (by rw [permMat_mul, mul_inv_cancel, permMat_one])
  refine ⟨hp, ?_⟩
  have : autMat 1 V = permMat π⁻¹ * autMat π V := by
    unfold autMat; rw [← Matrix.mul_assoc, permMat_mul, inv_mul_cancel]
  rw [this]
  exact pres_mul _ _ _ hpi hU

lemma psd_of (C : CSSCode Q k) (π : Equiv.Perm Q) (hxz : ∀ x ∈ C.cx, permVec π x ∈ C.cz)
    (hzx : ∀ z ∈ C.cz, permVec π z ∈ C.cx) :
    C.cx.map (permVec π) = C.cz ∧ C.cz.map (permVec π) = C.cx := by
  have hinj : Function.Injective (permVec π) := by
    intro x y h
    funext i
    have := congrFun h (π i)
    simpa [permVec_apply] using this
  have f1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.cx)
  have f2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.cz)
  have le1 : C.cx.map (permVec π) ≤ C.cz := by rintro _ ⟨x, hx, rfl⟩; exact hxz x hx
  have le2 : C.cz.map (permVec π) ≤ C.cx := by rintro _ ⟨z, hz, rfl⟩; exact hzx z hz
  have r1 := Submodule.finrank_mono le1
  have r2 := Submodule.finrank_mono le2
  exact ⟨Submodule.eq_of_le_of_finrank_eq le1 (by omega),
    Submodule.eq_of_le_of_finrank_eq le2 (by omega)⟩

lemma sd_linv (π : Equiv.Perm Q) :
    (localMat (fun _ => cH) * permMat π⁻¹) * selfDualMat π = 1 := by
  unfold selfDualMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permMat π⁻¹), permMat_mul, inv_mul_cancel, permMat_one,
    Matrix.one_mul, localMat_mul]
  simp only [cH_sq]
  exact localMat_one

lemma sd_rinv (π : Equiv.Perm Q) :
    selfDualMat π * (localMat (fun _ => cH) * permMat π⁻¹) = 1 := by
  unfold selfDualMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMat _), localMat_mul]
  simp only [cH_sq]
  rw [localMat_one, Matrix.one_mul, permMat_mul, mul_inv_cancel, permMat_one]

lemma sd_pres (C : CSSCode Q k) (π : Equiv.Perm Q) (hxz : ∀ x ∈ C.cx, permVec π x ∈ C.cz)
    (hzx : ∀ z ∈ C.cz, permVec π z ∈ C.cx) : Preserves C.toStabilizerCode (selfDualMat π) := by
  apply pres_of_linv _ _ _ (sd_linv π)
  intro v hv
  rw [C.space_eq] at hv ⊢
  have e1 : xPart (selfDualMat π *ᵥ v) = permVec π (zPart v) := by
    funext i
    unfold selfDualMat
    rw [xPart, pl_apply]
    simp [cH, qubitOf, bitType, permVec_apply, zPart]
  have e2 : zPart (selfDualMat π *ᵥ v) = permVec π (xPart v) := by
    funext i
    unfold selfDualMat
    rw [zPart, pl_apply]
    simp [cH, qubitOf, bitType, permVec_apply, xPart]
  rw [e1, e2]
  exact ⟨hzx _ hv.2, hxz _ hv.1⟩

end CSS

end AL3

open AutLimits AL3 in
/-- **Lemma 3** (physical factorization property of automorphism gates on indecomposable CSS
codes; arXiv:2609.19250v1, p. 40). Let `C` be an indecomposable `⟦n, k⟧` CSS code and
`U = U_π ⊗ᵢ Vᵢ` an automorphism gate of `C`. Exactly one of the following occurs:
(P) all `Vᵢ` are preserving-type, and `U_π` and `⊗ᵢ Vᵢ` are each automorphisms of `C`;
(E) all `Vᵢ` are exchange-type, `U_π H^{⊗n}` and `⊗ᵢ HᵢVᵢ` are each automorphisms of `C`; this
case occurs only when `C` is PSD.
Moreover (case (E)), for every self-duality automorphism `W = U_σ H^{⊗n}` of `C`, `U = W V` with
`V = (U_σ⁻¹ U_π)(⊗ᵢ HᵢVᵢ)` an automorphism gate of preserving type. Additionally, if `C` is SSD,
then `U_π` and `⊗ᵢ Vᵢ` are each automorphisms of `C`. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V))
    (HV : Q → GL (Fin 2) (ZMod 2))
    (hHV : ∀ i, (HV i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = cH * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) :
    Xor
      ((∀ i, IsPreserving1 (V i)) ∧ Preserves C.toStabilizerCode (permMat π) ∧
        Preserves C.toStabilizerCode (autMat 1 V))
      ((∀ i, IsExchange1 (V i)) ∧ Preserves C.toStabilizerCode (selfDualMat π) ∧
        Preserves C.toStabilizerCode (autMat 1 HV) ∧ IsPSD C) ∧
    ((∀ i, IsExchange1 (V i)) → ∀ σ : Equiv.Perm Q, IsSelfDualityAut C σ →
      autMat π V = selfDualMat σ * autMat (σ⁻¹ * π) HV ∧
      Preserves C.toStabilizerCode (autMat (σ⁻¹ * π) HV) ∧ ∀ i, IsPreserving1 (HV i)) ∧
    (IsSSD C → Preserves C.toStabilizerCode (permMat π) ∧
      Preserves C.toStabilizerCode (autMat 1 V)) := by
  have hQ : Nonempty Q := by
    have h1 := C.finrank_add
    have h2 := C.one_le_k
    rw [← Fintype.card_pos_iff]
    omega
  obtain ⟨i₀⟩ := hQ
  have hUa := pres_apply _ _ hU
  -- the X- and Z-images of the gate
  have hX : ∀ x ∈ C.cx, ∀ i, (autMat π V *ᵥ embX x) (Sum.inl i) =
      (V (π.symm i) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * x (π.symm i) := by
    intro x _ i
    unfold autMat; rw [pl_apply]; simp [embX, qubitOf, bitType]
  have hX' : ∀ x ∈ C.cx, ∀ i, (autMat π V *ᵥ embX x) (Sum.inr i) =
      (V (π.symm i) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * x (π.symm i) := by
    intro x _ i
    unfold autMat; rw [pl_apply]; simp [embX, qubitOf, bitType]
  have hZ : ∀ z ∈ C.cz, ∀ i, (autMat π V *ᵥ embZ z) (Sum.inl i) =
      (V (π.symm i) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * z (π.symm i) := by
    intro z _ i
    unfold autMat; rw [pl_apply]; simp [embZ, qubitOf, bitType]
  have hZ' : ∀ z ∈ C.cz, ∀ i, (autMat π V *ᵥ embZ z) (Sum.inr i) =
      (V (π.symm i) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * z (π.symm i) := by
    intro z _ i
    unfold autMat; rw [pl_apply]; simp [embZ, qubitOf, bitType]
  have caseP : (∀ i, IsPreserving1 (V i)) →
      Preserves C.toStabilizerCode (permMat π) ∧ Preserves C.toStabilizerCode (autMat 1 V) := by
    intro hP
    apply perm_both C π V hU
    · intro x hx
      have hm := hUa _ (embX_mem C x hx)
      rw [C.space_eq] at hm
      have e : xPart (autMat π V *ᵥ embX x) = permVec π x := by
        funext i; rw [xPart, hX x hx i, (pres_diag _ (hP _)).1, one_mul]; rfl
      rw [e] at hm; exact hm.1
    · intro z hz
      have hm := hUa _ (embZ_mem C z hz)
      rw [C.space_eq] at hm
      have e : zPart (autMat π V *ᵥ embZ z) = permVec π z := by
        funext i; rw [zPart, hZ' z hz i, (pres_diag _ (hP _)).2, one_mul]; rfl
      rw [e] at hm; exact hm.2
  have caseEx : (∀ i, IsExchange1 (V i)) → ∀ x ∈ C.cx, permVec π x ∈ C.cz := by
    intro hE x hx
    have hm := hUa _ (embX_mem C x hx)
    rw [C.space_eq] at hm
    have e : zPart (autMat π V *ᵥ embX x) = permVec π x := by
      funext i; rw [zPart, hX' x hx i, (hE _).1, one_mul]; rfl
    rw [e] at hm; exact hm.2
  have caseEz : (∀ i, IsExchange1 (V i)) → ∀ z ∈ C.cz, permVec π z ∈ C.cx := by
    intro hE z hz
    have hm := hUa _ (embZ_mem C z hz)
    rw [C.space_eq] at hm
    have e : xPart (autMat π V *ᵥ embZ z) = permVec π z := by
      funext i; rw [xPart, hZ z hz i, (hE _).2, one_mul]; rfl
    rw [e] at hm; exact hm.1
  have hHVl : localMat (fun i => (HV i : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      localMat (fun _ => cH) * localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    rw [localMat_mul]; congr 1; funext i; exact hHV i
  have hsdinv : ∀ σ : Equiv.Perm Q, Preserves C.toStabilizerCode (selfDualMat σ) →
      Preserves C.toStabilizerCode (localMat (fun _ => cH) * permMat σ⁻¹) :=
    fun σ hσ => pres_inv _ _ _ hσ (sd_linv σ) (sd_rinv σ)
  have caseE : (∀ i, IsExchange1 (V i)) → Preserves C.toStabilizerCode (selfDualMat π) ∧
      Preserves C.toStabilizerCode (autMat 1 HV) ∧ IsPSD C := by
    intro hE
    have hsd := sd_pres C π (caseEx hE) (caseEz hE)
    refine ⟨hsd, ?_, ⟨π, psd_of C π (caseEx hE) (caseEz hE)⟩⟩
    have : autMat 1 HV = (localMat (fun _ => cH) * permMat π⁻¹) * autMat π V := by
      unfold autMat
      rw [permMat_one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat π⁻¹),
        permMat_mul, inv_mul_cancel, permMat_one, Matrix.one_mul, hHVl]
    rw [this]
    exact pres_mul _ _ _ (hsdinv π hsd) hU
  refine ⟨?_, ?_, ?_⟩
  · rcases AutLimits.lemma_2 C hC π V hU with hN | hE
    · have hP : ∀ i, IsPreserving1 (V i) := fun i => (not_exch_iff _).mp (hN i)
      left
      exact ⟨⟨hP, caseP hP⟩, fun hB => hN i₀ (hB.1 i₀)⟩
    · right
      exact ⟨⟨hE, caseE hE⟩, fun hA => (not_exch_iff _).mpr (hA.1 i₀) (hE i₀)⟩
  · intro hE σ hσ
    have hid : autMat (σ⁻¹ * π) HV = (localMat (fun _ => cH) * permMat σ⁻¹) * autMat π V := by
      unfold autMat
      rw [hHVl]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMat σ⁻¹), permMat_mul, ← Matrix.mul_assoc (localMat _) (permMat _),
        localMat_perm_comm, Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [hid, ← Matrix.mul_assoc, sd_rinv, Matrix.one_mul]
    · rw [hid]; exact pres_mul _ _ _ (hsdinv σ hσ) hU
    · intro i
      unfold IsPreserving1
      rw [hHV i]
      simp only [cH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.head_fin_const, zero_mul, one_mul, zero_add, add_zero]
      exact exch_diag _ (hE i)
  · intro hS
    rcases AutLimits.lemma_2 C hC π V hU with hN | hE
    · exact caseP (fun i => (not_exch_iff _).mp (hN i))
    · unfold IsSSD at hS
      apply perm_both C π V hU
      · intro x hx; have := caseEx hE x hx; rwa [← hS] at this
      · intro z hz; have := caseEz hE z hz; rwa [hS] at this
