-- Prove2me | solution 1 for RepGQML.commutant_structure
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:36:29.59164+00:00
-- url     : https://prove2.me/submissions/b63f51f0-7398-4152-9c1b-e286cda5c1b9

import Mathlib
import Definitions.hex_c6.hex_26.Def_RepGQML_IsIrrepDecomposition
import Definitions.hex_13.hex_a3.Def_RepGQML_commutant
import Definitions.hex_fc.hex_a6.Def_RepGQML_groupAlgebra

open RepGQML
open scoped TensorProduct

namespace E151

section A
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Inv (U : Representation ℂ G H) (P : Submodule ℂ H) : Prop := ∀ g, ∀ x ∈ P, U g x ∈ P

lemma U_inv (U : Representation ℂ G H) (g : G) (x : H) : U g (U g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

lemma inv_orth {U : Representation ℂ G H} (hU : IsUnitaryRep U) {P : Submodule ℂ H} (hP : Inv U P) :
    Inv U Pᗮ := by
  intro g x hx y hy
  have : inner ℂ (U g x) y = inner ℂ x (U g⁻¹ y) := by
    have := hU g x (U g⁻¹ y)
    rw [U_inv] at this
    exact this
  rw [Submodule.mem_orthogonal] at hx
  -- want inner y (U g x) = 0
  rw [← inner_conj_symm, this]
  have : U g⁻¹ y ∈ P := hP g⁻¹ y hy
  simp [hx _ this]

/-- minimal invariant subspaces -/
def Minl (U : Representation ℂ G H) (W : Submodule ℂ H) : Prop :=
  Inv U W ∧ W ≠ ⊥ ∧ ∀ P : Submodule ℂ H, P ≤ W → Inv U P → P = ⊥ ∨ P = W

variable [FiniteDimensional ℂ H]

lemma exists_decomp (U : Representation ℂ G H) (hU : IsUnitaryRep U) :
    ∀ (n : ℕ) (S : Submodule ℂ H), Inv U S → Module.finrank ℂ S = n →
    ∃ F : Finset (Submodule ℂ H), (∀ W ∈ F, Minl U W) ∧ (∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → W ≤ W'ᗮ) ∧
      (⨆ W ∈ F, W) = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hn
  by_cases hbot : S = ⊥
  · exact ⟨∅, by simp, by simp, by simp [hbot]⟩
  -- choose minimal nonzero invariant subspace in S
  have hne : ∃ k, ∃ W : Submodule ℂ H, W ≤ S ∧ Inv U W ∧ W ≠ ⊥ ∧ Module.finrank ℂ W = k :=
    ⟨_, S, le_rfl, hS, hbot, rfl⟩
  obtain ⟨W, hWS, hWi, hWb, hWk⟩ : ∃ W : Submodule ℂ H, W ≤ S ∧ Inv U W ∧ W ≠ ⊥ ∧
      ∀ P : Submodule ℂ H, P ≤ S → Inv U P → P ≠ ⊥ → Module.finrank ℂ W ≤ Module.finrank ℂ P := by
    classical
    let k := Nat.find hne
    obtain ⟨W, h1, h2, h3, h4⟩ := Nat.find_spec hne
    refine ⟨W, h1, h2, h3, fun P hP hPi hPb => ?_⟩
    rw [h4]
    exact Nat.find_min' hne ⟨P, hP, hPi, hPb, rfl⟩
  have hWmin : Minl U W := by
    refine ⟨hWi, hWb, fun P hP hPi => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := hWk P (hP.trans hWS) hPi hcon.1
    have h2 : P < W := lt_of_le_of_ne hP hcon.2
    have := Submodule.finrank_lt_finrank_of_lt h2
    omega
  set S' := S ⊓ Wᗮ with hS'
  have hS'i : Inv U S' := fun g x hx => ⟨hS g x hx.1, inv_orth hU hWi g x hx.2⟩
  have hlt : S' < S := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have : W ≤ S' := by
      rw [h]; exact hWS
    have h2 : W ≤ Wᗮ := fun x hx => this hx |>.2
    apply hWb
    rw [eq_bot_iff]
    intro x hx
    have := h2 hx x hx
    simpa using this
  obtain ⟨F', h1, h2, h3⟩ := ih (Module.finrank ℂ S') (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) S' hS'i rfl
  classical
  refine ⟨insert W F', ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hWmin
    · exact h1 V hV
  · have hle : ∀ V ∈ F', V ≤ Wᗮ := by
      intro V hV
      have : V ≤ S' := by rw [← h3]; exact le_iSup₂ (f := fun W (_ : W ∈ F') => W) V hV
      exact this.trans inf_le_right
    intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]; exact (Submodule.isOrtho_iff_le.mp ((Submodule.isOrtho_iff_le.mpr (hle B hB)).symm))
    · rw [hB]; exact hle A hA
    · exact h2 A hA B hB hAB
  · rw [Finset.iSup_insert, h3]
    apply le_antisymm
    · exact sup_le hWS inf_le_left
    · intro x hx
      have hxW : W.starProjection x ∈ W := Submodule.starProjection_apply_mem W x
      have hxW' : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
      exact Submodule.mem_sup.mpr ⟨_, hxW, _, ⟨S.sub_mem hx (hWS hxW), hxW'⟩, by abel⟩


end A

section B
variable {G : Type*} [Group G]

def Irr {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ P : Submodule ℂ V, (∀ g, ∀ x ∈ P, ρ g x ∈ P) → P = ⊥ ∨ P = ⊤

lemma irr_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    Irr ρ ↔ ρ.IsIrreducible := by
  constructor
  · rintro ⟨hn, h⟩
    have : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⊥, ⊤, fun hh => ?_⟩
      have := congrArg Subrepresentation.toSubmodule hh
      exact bot_ne_top this
    refine ⟨fun Q => ?_⟩
    rcases h Q.toSubmodule Q.apply_mem_toSubmodule with h1 | h1
    · left; exact Subrepresentation.toSubmodule_injective h1
    · right; exact Subrepresentation.toSubmodule_injective h1
  · intro hI
    refine ⟨?_, fun P hP => ?_⟩
    · by_contra hh
      rw [not_nontrivial_iff_subsingleton] at hh
      obtain ⟨hne⟩ := hI.toNontrivial
      obtain ⟨a, b, hab⟩ := hne
      apply hab
      have : a = b := by
        ext x
        simp [Subsingleton.elim x 0]
      exact this
    · rcases hI.eq_bot_or_eq_top ⟨P, fun g v hv => hP g v hv⟩ with h1 | h1
      · left; exact congrArg Subrepresentation.toSubmodule h1
      · right; exact congrArg Subrepresentation.toSubmodule h1
end B

section C
variable {G : Type*} [Group G]

lemma inner_rep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Representation ℂ G H}
    (hU : IsUnitaryRep U) (g : G) (w y : H) : inner ℂ w (U g y) = inner ℂ (U g⁻¹ w) y := by
  have := hU g (U g⁻¹ w) y
  rw [U_inv] at this
  exact this

def restrictRep {H : Type*} [AddCommGroup H] [Module ℂ H] (U : Representation ℂ G H)
    (W : Submodule ℂ H) (h : ∀ g, ∀ x ∈ W, U g x ∈ W) : Representation ℂ G W where
  toFun g := (U g).restrict (fun x hx => h g x hx)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

lemma restrictRep_apply {H : Type*} [AddCommGroup H] [Module ℂ H] (U : Representation ℂ G H)
    (W : Submodule ℂ H) (h : ∀ g, ∀ x ∈ W, U g x ∈ W) (g : G) (x : W) :
    ((restrictRep U W h g x : W) : H) = U g x := rfl

lemma restrictRep_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Representation ℂ G H} (hU : IsUnitaryRep U) (W : Submodule ℂ H) (h : ∀ g, ∀ x ∈ W, U g x ∈ W) :
    IsUnitaryRep (restrictRep U W h) := fun g x y => hU g x y

lemma restrictRep_irr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Representation ℂ G H} {W : Submodule ℂ H} (hm : Minl U W) :
    (restrictRep U W hm.1).IsIrreducible := by
  rw [← irr_iff]
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hm.2.1, fun P hP => ?_⟩
  have hQ : Inv U (P.map W.subtype) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨restrictRep U W hm.1 g x, hP g x hx, rfl⟩
  have hQW : P.map W.subtype ≤ W := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  rcases hm.2.2 _ hQW hQ with h | h
  · left
    rw [← Submodule.map_bot W.subtype] at h
    exact Submodule.map_injective_of_injective W.injective_subtype h
  · right
    have h' : P.map W.subtype = (⊤ : Submodule ℂ W).map W.subtype := by
      rw [h, Submodule.map_subtype_top]
    exact Submodule.map_injective_of_injective W.injective_subtype h'

def conjRep {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : Representation ℂ G A) (e : A ≃ₗ[ℂ] B) : Representation ℂ G B where
  toFun g := (e : A →ₗ[ℂ] B) ∘ₗ ρ g ∘ₗ (e.symm : B →ₗ[ℂ] A)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

lemma conjRep_apply {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : Representation ℂ G A) (e : A ≃ₗ[ℂ] B) (g : G) (b : B) :
    conjRep ρ e g b = e (ρ g (e.symm b)) := rfl

lemma conjRep_irr {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {ρ : Representation ℂ G A} (e : A ≃ₗ[ℂ] B) (h : Irr ρ) : Irr (conjRep ρ e) := by
  obtain ⟨hn, h⟩ := h
  refine ⟨e.symm.toEquiv.nontrivial, fun P hP => ?_⟩
  have hP' : ∀ g, ∀ x ∈ P.comap (e : A →ₗ[ℂ] B), ρ g x ∈ P.comap (e : A →ₗ[ℂ] B) := by
    intro g x hx
    have := hP g _ hx
    simpa [conjRep_apply] using this
  rcases h _ hP' with h1 | h1
  · left
    rw [eq_bot_iff]
    intro y hy
    have : e.symm y ∈ P.comap (e : A →ₗ[ℂ] B) := by simpa using hy
    rw [h1] at this
    simp at this
    simp [this]
  · right
    rw [eq_top_iff]
    intro y _
    have : e.symm y ∈ P.comap (e : A →ₗ[ℂ] B) := by rw [h1]; trivial
    simpa using this

lemma conjRep_unitary {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {ρ : Representation ℂ G A} (e : A ≃ₗᵢ[ℂ] B) (h : IsUnitaryRep ρ) :
    IsUnitaryRep (conjRep ρ e.toLinearEquiv) := by
  intro g x y
  simp only [conjRep_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.inner_map_map]
  rw [h]
  simp

lemma areEquiv_refl {A : Type*} [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G A) :
    AreEquivalent ρ ρ := ⟨LinearMap.id, fun g => rfl, Function.bijective_id⟩

lemma areEquiv_symm {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {ρ : Representation ℂ G A} {σ : Representation ℂ G B} (h : AreEquivalent ρ σ) :
    AreEquivalent σ ρ := by
  obtain ⟨φ, hφ, hb⟩ := h
  let e := LinearEquiv.ofBijective φ hb
  refine ⟨e.symm, fun g => ?_, e.symm.bijective⟩
  ext x
  apply hb.1
  have h1 := LinearMap.congr_fun (hφ g) (e.symm x)
  have h2 : φ (e.symm x) = x := e.apply_symm_apply x
  have h3 : φ (e.symm (σ g x)) = σ g x := e.apply_symm_apply _
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [h2] at h1
  exact h3.trans h1.symm

lemma areEquiv_trans {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    {ρ : Representation ℂ G A} {σ : Representation ℂ G B} {τ : Representation ℂ G C}
    (h : AreEquivalent ρ σ) (h' : AreEquivalent σ τ) : AreEquivalent ρ τ := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨φ', hφ', hb'⟩ := h'
  refine ⟨φ' ∘ₗ φ, fun g => ?_, hb'.comp hb⟩
  rw [LinearMap.comp_assoc, hφ g, ← LinearMap.comp_assoc, hφ' g, LinearMap.comp_assoc]

lemma areEquiv_conj {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : Representation ℂ G A) (e : A ≃ₗ[ℂ] B) : AreEquivalent ρ (conjRep ρ e) := by
  refine ⟨e, fun g => ?_, e.bijective⟩
  ext x; simp [conjRep_apply]

end C

section D
variable {G : Type*} [Group G]

lemma schur_isometry {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    (σ : Representation ℂ G A) (τ : Representation ℂ G B) (hσ : IsUnitaryRep σ) (hτ : IsUnitaryRep τ)
    (hirr : σ.IsIrreducible) (f : A →ₗ[ℂ] B) (hf : ∀ g v, f (σ g v) = τ g (f v))
    (hbij : Function.Bijective f) :
    ∃ ψ : A →ₗᵢ[ℂ] B, (∀ g v, ψ (σ g v) = τ g (ψ v)) ∧ Function.Bijective ψ := by
  have hS : ∀ g v, (LinearMap.adjoint f ∘ₗ f) (σ g v) = σ g ((LinearMap.adjoint f ∘ₗ f) v) := by
    intro g v
    apply ext_inner_left ℂ
    intro w
    simp only [LinearMap.comp_apply]
    rw [inner_rep hσ, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, hf,
      inner_rep hτ, ← hf]
  let S : Representation.IntertwiningMap σ σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap σ σ (LinearMap.adjoint f ∘ₗ f) hS
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := σ)).2 S
  have hc' : ∀ v, LinearMap.adjoint f (f v) = c • v := by
    intro v
    have := congrArg (fun T : Representation.IntertwiningMap σ σ => T v) hc
    simpa [S] using this.symm
  have hinner : ∀ a b, inner ℂ (f a) (f b) = c * inner ℂ a b := by
    intro a b
    rw [← LinearMap.adjoint_inner_right, hc', inner_smul_right]
  obtain ⟨a0, ha0⟩ : ∃ a0 : A, a0 ≠ 0 := by
    haveI := ((irr_iff σ).mpr hirr).1
    exact exists_ne 0
  have ha0' : 0 < ‖a0‖ := norm_pos_iff.mpr ha0
  set s : ℝ := ‖f a0‖ / ‖a0‖ with hs
  have hfa0 : f a0 ≠ 0 := fun h => ha0 (hbij.1 (by rw [h, map_zero]))
  have hspos : 0 < s := div_pos (norm_pos_iff.mpr hfa0) ha0'
  have hcs : c = ((s : ℂ))^2 := by
    have h1 := hinner a0 a0
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖a0‖ : ℂ))^2 ≠ 0 := by
      have : (‖a0‖ : ℂ) ≠ 0 := by exact_mod_cast ha0'.ne'
      exact pow_ne_zero 2 this
    have : c = ((‖f a0‖ : ℂ))^2 / ((‖a0‖ : ℂ))^2 := by
      rw [eq_div_iff h2]
      exact h1.symm
    rw [this, hs]
    push_cast
    ring
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  let ψ : A →ₗᵢ[ℂ] B := LinearMap.isometryOfInner ((s : ℂ)⁻¹ • f) (by
    intro a b
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hinner, hcs]
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp)
  refine ⟨ψ, fun g v => ?_, ?_⟩
  · show (s : ℂ)⁻¹ • f (σ g v) = τ g ((s : ℂ)⁻¹ • f v)
    rw [hf, map_smul]
  · refine ⟨ψ.injective, fun y => ?_⟩
    obtain ⟨a, rfl⟩ := hbij.2 y
    refine ⟨(s : ℂ) • a, ?_⟩
    show (s : ℂ)⁻¹ • f ((s : ℂ) • a) = f a
    rw [map_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul]

end D

section E
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

lemma exists_classes {I : Type*} [Finite I] (R : I → I → Prop) (hr : Equivalence R) :
    ∃ (n : ℕ) (c : I → Fin n), Function.Surjective c ∧ ∀ i j, c i = c j ↔ R i j := by
  classical
  let s : Setoid I := ⟨R, hr⟩
  haveI : Finite (Quotient s) := Quotient.finite s
  let e := Finite.equivFin (Quotient s)
  refine ⟨_, fun i => e (Quotient.mk s i), ?_, ?_⟩
  · intro κ
    obtain ⟨q, rfl⟩ := e.surjective κ
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, rfl⟩
  · intro i j
    rw [e.apply_eq_iff_eq]
    exact Quotient.eq (r := s)


lemma exists_Φ {n : ℕ} (m d : Fin n → ℕ) (v : (Σ κ : Fin n, Fin (m κ) × Fin (d κ)) → H)
    (hon : Orthonormal ℂ v) (hspan : ⊤ ≤ Submodule.span ℂ (Set.range v)) :
    ∃ Φ : H ≃ₗᵢ[ℂ] IrrepSum m (fun k => EuclideanSpace ℂ (Fin (d k))),
      ∀ κ j a, Φ (v ⟨κ, j, a⟩) = PiLp.single 2 κ ((EuclideanSpace.basisFun (Fin (m κ)) ℂ j) ⊗ₜ[ℂ]
          (EuclideanSpace.basisFun (Fin (d κ)) ℂ a)) := by
  let B' : OrthonormalBasis (Σ κ : Fin n, Fin (m κ) × Fin (d κ)) ℂ H := OrthonormalBasis.mk hon hspan
  let B : OrthonormalBasis (Σ κ : Fin n, Fin (m κ) × Fin (d κ)) ℂ
      (IrrepSum m (fun k => EuclideanSpace ℂ (Fin (d k)))) := Pi.orthonormalBasis (fun κ =>
    (EuclideanSpace.basisFun (Fin (m κ)) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin (d κ)) ℂ))
  refine ⟨B'.equiv B (Equiv.refl _), fun κ j a => ?_⟩
  have h1 := B'.equiv_apply_basis B (Equiv.refl _) ⟨κ, j, a⟩
  have h2 := Pi.orthonormalBasis_apply (𝕜 := ℂ) (fun κ =>
    (EuclideanSpace.basisFun (Fin (m κ)) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin (d κ)) ℂ))
    ⟨κ, (j, a)⟩
  have h3 : B' ⟨κ, j, a⟩ = v ⟨κ, j, a⟩ := by simp [B']
  rw [OrthonormalBasis.tensorProduct_apply] at h2
  exact h3 ▸ h1.trans h2

lemma phi_apply {n : ℕ} (m d : Fin n → ℕ) (v : (Σ κ : Fin n, Fin (m κ) × Fin (d κ)) → H)
    (Φ : H ≃ₗᵢ[ℂ] IrrepSum m (fun k => EuclideanSpace ℂ (Fin (d k))))
    (hΦ : ∀ κ j a, Φ (v ⟨κ, j, a⟩) = PiLp.single 2 κ ((EuclideanSpace.basisFun (Fin (m κ)) ℂ j) ⊗ₜ[ℂ]
          (EuclideanSpace.basisFun (Fin (d κ)) ℂ a)))
    (κ : Fin n) (j : Fin (m κ)) (f : EuclideanSpace ℂ (Fin (d κ)) →ₗ[ℂ] H)
    (hf : ∀ a, f (EuclideanSpace.basisFun (Fin (d κ)) ℂ a) = v ⟨κ, j, a⟩) (y : EuclideanSpace ℂ (Fin (d κ))) :
    Φ (f y) = PiLp.single 2 κ ((EuclideanSpace.basisFun (Fin (m κ)) ℂ j) ⊗ₜ[ℂ] y) := by
  let sing : (EuclideanSpace ℂ (Fin (m κ)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d κ))) →ₗ[ℂ]
      IrrepSum m (fun k => EuclideanSpace ℂ (Fin (d k))) :=
    (WithLp.linearEquiv 2 ℂ (∀ k, EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d k)))).symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun k => EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d k))) κ
  have hs : ∀ z, PiLp.single 2 κ z = sing z := fun z => rfl
  have hL : (Φ.toLinearEquiv.toLinearMap ∘ₗ f) =
      sing ∘ₗ TensorProduct.mk ℂ _ _ (EuclideanSpace.basisFun (Fin (m κ)) ℂ j) := by
    refine (EuclideanSpace.basisFun (Fin (d κ)) ℂ).toBasis.ext fun a => ?_
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis]
    rw [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hf, hΦ, hs]
    rfl
  have := LinearMap.congr_fun hL y
  simpa [hs] using this

lemma ortho_inner (U : Representation ℂ G H) {I : Type*} (W : I → Submodule ℂ H)
    (horth : ∀ i j, i ≠ j → W i ≤ (W j)ᗮ) {i i' : I} (h : i ≠ i') {x y : H} (hx : x ∈ W i) (hy : y ∈ W i') :
    inner ℂ x y = 0 := by
  have := (Submodule.mem_orthogonal _ _).mp (horth i i' h hx) y hy
  rw [← inner_conj_symm, this]; simp

set_option maxHeartbeats 1000000 in
lemma construct (U : Representation ℂ G H) (hU : IsUnitaryRep U) {I : Type*} [Fintype I]
    (W : I → Submodule ℂ H) (hW : ∀ i, Minl U (W i)) (horth : ∀ i j, i ≠ j → W i ≤ (W j)ᗮ)
    (htop : ⨆ i, W i = ⊤) :
    ∃ (n : ℕ) (m d : Fin n → ℕ)
        (ρ : ∀ k, Representation ℂ G (EuclideanSpace ℂ (Fin (d k))))
        (Φ : H ≃ₗᵢ[ℂ] IrrepSum m fun k => EuclideanSpace ℂ (Fin (d k))),
        (∀ k, 1 ≤ m k) ∧ IsIrrepDecomposition U m (fun k => EuclideanSpace ℂ (Fin (d k))) ρ
          Φ.toLinearEquiv := by
  classical
  let ρW : ∀ i, Representation ℂ G (W i) := fun i => restrictRep U (W i) (hW i).1
  have hρirr : ∀ i, (ρW i).IsIrreducible := fun i => restrictRep_irr (hW i)
  have hρuni : ∀ i, IsUnitaryRep (ρW i) := fun i => restrictRep_unitary hU _ _
  obtain ⟨n, c, hcs, hc⟩ := exists_classes (I := I) (fun i j => AreEquivalent (ρW i) (ρW j))
    ⟨fun i => areEquiv_refl _, areEquiv_symm, areEquiv_trans⟩
  choose r hr using hcs
  let d : Fin n → ℕ := fun κ => Module.finrank ℂ (W (r κ))
  let e : ∀ κ, W (r κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d κ)) := fun κ => (stdOrthonormalBasis ℂ (W (r κ))).repr
  let ρ : ∀ κ, Representation ℂ G (EuclideanSpace ℂ (Fin (d κ))) :=
    fun κ => conjRep (ρW (r κ)) (e κ).toLinearEquiv
  have hρ_irr : ∀ κ, (ρ κ).IsIrreducible := fun κ =>
    (irr_iff _).mp (conjRep_irr _ ((irr_iff _).mpr (hρirr _)))
  have hρ_uni : ∀ κ, IsUnitaryRep (ρ κ) := fun κ => conjRep_unitary (e κ) (hρuni _)
  have hρ_ineq : ∀ κ κ', κ ≠ κ' → ¬ AreEquivalent (ρ κ) (ρ κ') := by
    intro κ κ' hne h
    apply hne
    have h1 : AreEquivalent (ρW (r κ)) (ρW (r κ')) :=
      areEquiv_trans (areEquiv_conj _ (e κ).toLinearEquiv)
        (areEquiv_trans h (areEquiv_symm (areEquiv_conj _ (e κ').toLinearEquiv)))
    have := (hc (r κ) (r κ')).mpr h1
    rwa [hr, hr] at this
  -- isometric intertwiners
  have hι : ∀ κ (i : {i // c i = κ}), ∃ ψ : EuclideanSpace ℂ (Fin (d κ)) →ₗᵢ[ℂ] W i.1,
      (∀ g v, ψ (ρ κ g v) = ρW i.1 g (ψ v)) ∧ Function.Bijective ψ := by
    intro κ i
    have h1 : AreEquivalent (ρW (r κ)) (ρW i.1) := by
      apply areEquiv_symm
      rw [← hc]
      rw [hr, i.2]
    obtain ⟨φ, hφ, hb⟩ := h1
    refine schur_isometry (ρ κ) (ρW i.1) (hρ_uni κ) (hρuni _) (hρ_irr κ)
      (φ ∘ₗ ((e κ).symm.toLinearEquiv : _ →ₗ[ℂ] _)) ?_ ?_
    · intro g v
      have := LinearMap.congr_fun (hφ g) ((e κ).symm v)
      simp only [LinearMap.comp_apply] at this ⊢
      simp only [ρ, conjRep_apply]
      simpa using this
    · exact hb.comp (e κ).symm.bijective
  choose ψ hψeq hψb using hι
  let ι : ∀ κ, {i // c i = κ} → EuclideanSpace ℂ (Fin (d κ)) →ₗᵢ[ℂ] H :=
    fun κ i => (W i.1).subtypeₗᵢ.comp (ψ κ i)
  have hιeq : ∀ κ i g v, ι κ i (ρ κ g v) = U g (ι κ i v) := by
    intro κ i g v
    show ((ψ κ i (ρ κ g v) : W i.1) : H) = U g ((ψ κ i v : W i.1) : H)
    rw [hψeq]; rfl
  have hιmem : ∀ κ i y, ι κ i y ∈ W i.1 := fun κ i y => (ψ κ i y).2
  have hιrange : ∀ κ i, ∀ x ∈ W i.1, ∃ y, ι κ i y = x := by
    intro κ i x hx
    obtain ⟨y, hy⟩ := (hψb κ i).2 ⟨x, hx⟩
    exact ⟨y, by simp [ι, hy]⟩
  let m : Fin n → ℕ := fun κ => Fintype.card {i // c i = κ}
  let eF : ∀ κ, {i // c i = κ} ≃ Fin (m κ) := fun κ => Fintype.equivFin _
  have hm : ∀ κ, 1 ≤ m κ := fun κ => Fintype.card_pos_iff.mpr ⟨⟨r κ, hr κ⟩⟩
  let V : Fin n → Type := fun κ => EuclideanSpace ℂ (Fin (d κ))
  let J := Σ κ : Fin n, Fin (m κ) × Fin (d κ)
  let v : J → H := fun x => ι x.1 ((eF x.1).symm x.2.1) (EuclideanSpace.basisFun (Fin (d x.1)) ℂ x.2.2)
  have hortho : ∀ κ κ' (i : {i // c i = κ}) (i' : {i // c i = κ'}), i.1 ≠ i'.1 → ∀ y y',
      inner ℂ (ι κ i y) (ι κ' i' y') = 0 := fun κ κ' i i' h y y' =>
    ortho_inner U W horth h (hιmem κ i y) (hιmem κ' i' y')
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨κ, j, a⟩ ⟨κ', j', a'⟩
    by_cases hκ : κ = κ'
    · subst hκ
      by_cases hj : j = j'
      · subst hj
        simp only [v, LinearIsometry.inner_map_map]
        have := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (d κ)) ℂ).orthonormal a a'
        rw [this]
        by_cases ha : a = a'
        · subst ha; simp
        · have h2 : (⟨κ, j, a⟩ : J) ≠ ⟨κ, j, a'⟩ := by simp [ha]
          simp [ha, h2]
      · have hne : ((eF κ).symm j).1 ≠ ((eF κ).symm j').1 := fun h =>
          hj ((eF κ).symm.injective (Subtype.ext h))
        have h2 : (⟨κ, j, a⟩ : J) ≠ ⟨κ, j', a'⟩ := by simp [hj]
        rw [if_neg h2]
        exact hortho _ _ _ _ hne _ _
    · have hne : ((eF κ).symm j).1 ≠ ((eF κ').symm j').1 := by
        intro h
        apply hκ
        rw [← ((eF κ).symm j).2, ← ((eF κ').symm j').2, h]
      have h2 : (⟨κ, j, a⟩ : J) ≠ ⟨κ', j', a'⟩ := by simp [hκ]
      rw [if_neg h2]
      exact hortho _ _ _ _ hne _ _
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← htop]
    refine iSup_le fun i => ?_
    intro x hx
    obtain ⟨y, rfl⟩ := hιrange (c i) ⟨i, rfl⟩ x hx
    rw [← (EuclideanSpace.basisFun (Fin (d (c i))) ℂ).sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c i, eF (c i) ⟨i, rfl⟩, a⟩, ?_⟩)
    simp [v]
  obtain ⟨Φ, hΦv⟩ := exists_Φ m d v hon hspan
  have hΦ : ∀ κ j y, Φ (ι κ ((eF κ).symm j) y) =
      PiLp.single 2 κ ((EuclideanSpace.basisFun (Fin (m κ)) ℂ j) ⊗ₜ[ℂ] y) := fun κ j y =>
    phi_apply m d v Φ hΦv κ j (ι κ ((eF κ).symm j)).toLinearMap (fun a => rfl) y
  refine ⟨n, m, d, ρ, Φ, hm, ⟨hρ_irr, hρ_uni, hρ_ineq, ?_⟩⟩
  have hatom : ∀ g κ j y κ', Φ (U g (ι κ ((eF κ).symm j) y)) κ' =
      TensorProduct.map LinearMap.id (ρ κ' g) (Φ (ι κ ((eF κ).symm j) y) κ') := by
    intro g κ j y κ'
    rw [← hιeq, hΦ, hΦ]
    by_cases hk : κ' = κ
    · subst hk
      simp [PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne 2 hk, PiLp.single_eq_of_ne 2 hk]; simp
  intro g x κ'
  have hx : x ∈ Submodule.span ℂ (Set.range v) := hspan (Submodule.mem_top)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨κ, j, a⟩, rfl⟩ := hx
    exact hatom g κ j _ κ'
  | zero => simp only [map_zero, PiLp.zero_apply]
  | add x y _ _ hx hy => simp only [map_add, PiLp.add_apply, hx, hy]
  | smul a x _ hx => simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, hx]


theorem exists_irrep (U : Representation ℂ G H) (hU : IsUnitaryRep U) :
    ∃ (n : ℕ) (m d : Fin n → ℕ)
        (ρ : ∀ k, Representation ℂ G (EuclideanSpace ℂ (Fin (d k))))
        (Φ : H ≃ₗᵢ[ℂ] IrrepSum m fun k => EuclideanSpace ℂ (Fin (d k))),
        (∀ k, 1 ≤ m k) ∧ IsIrrepDecomposition U m (fun k => EuclideanSpace ℂ (Fin (d k))) ρ
          Φ.toLinearEquiv := by
  obtain ⟨F, h1, h2, h3⟩ := exists_decomp U hU _ ⊤ (fun g x _ => trivial) rfl
  refine construct U hU (I := ↥F) (fun i => i.1) (fun i => h1 i.1 i.2)
    (fun i j hij => h2 _ i.2 _ j.2 (fun h => hij (Subtype.ext h))) ?_
  rw [← h3, iSup_subtype]

end E

section F
variable {G : Type*} [Group G]

lemma schur_zero {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (σ : Representation ℂ G A) (τ : Representation ℂ G B) (hσ : σ.IsIrreducible)
    (hτ : τ.IsIrreducible) (hne : ¬ AreEquivalent σ τ) (f : A →ₗ[ℂ] B)
    (hf : ∀ g v, f (σ g v) = τ g (f v)) : f = 0 := by
  let F : Representation.IntertwiningMap σ τ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap σ τ f hf
  rcases Representation.IsIrreducible.bijective_or_eq_zero F with h | h
  · exfalso
    exact hne ⟨f, fun g => LinearMap.ext (hf g), h⟩
  · exact congrArg Representation.IntertwiningMap.toLinearMap h

lemma schur_scalar {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (σ : Representation ℂ G A) (hσ : σ.IsIrreducible) (f : A →ₗ[ℂ] A)
    (hf : ∀ g v, f (σ g v) = σ g (f v)) : ∃ c : ℂ, f = c • LinearMap.id := by
  let F : Representation.IntertwiningMap σ σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap σ σ f hf
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := σ)).2 F
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have := congrArg (fun T : Representation.IntertwiningMap σ σ => T v) hc
  simpa [F] using this.symm

lemma commutant_iff_comm {H : Type*} [AddCommGroup H] [Module ℂ H] (U : Representation ℂ G H)
    (T : Module.End ℂ H) :
    T ∈ commutant (groupAlgebra U) ↔ ∀ g x, T (U g x) = U g (T x) := by
  unfold commutant groupAlgebra
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h g x
    have := h (U g) (Algebra.subset_adjoin ⟨g, rfl⟩)
    exact (LinearMap.congr_fun this x).symm
  · intro h a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact LinearMap.ext fun v => (h g v).symm
    | algebraMap r => exact Algebra.commutes r T
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]


end F

section T
variable {m : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

noncomputable def coordFn (m : ℕ) (i : Fin m) : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ℂ :=
  (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.coord i

lemma coordFn_apply (i : Fin m) (u : EuclideanSpace ℂ (Fin m)) : coordFn m i u = u i := by
  simp [coordFn]

noncomputable def piP (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m : ℕ) (i : Fin m) :
    (EuclideanSpace ℂ (Fin m) ⊗[ℂ] V) →ₗ[ℂ] V :=
  (TensorProduct.lid ℂ V).toLinearMap ∘ₗ TensorProduct.map (coordFn m i) LinearMap.id

lemma piP_tmul (i : Fin m) (u : EuclideanSpace ℂ (Fin m)) (v : V) :
    piP V m i (u ⊗ₜ[ℂ] v) = u i • v := by
  simp [piP, coordFn_apply]

lemma piP_map (i : Fin m) (f : V →ₗ[ℂ] W) (z : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V) :
    piP W m i (TensorProduct.map LinearMap.id f z) = f (piP V m i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [piP_tmul]
  | add x y hx hy => simp [hx, hy]

lemma tensor_expand (z : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V) :
    z = ∑ i, (EuclideanSpace.basisFun (Fin m) ℂ i) ⊗ₜ[ℂ] piP V m i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [piP_tmul]
    have : ∀ i, (EuclideanSpace.basisFun (Fin m) ℂ i) ⊗ₜ[ℂ] (u i • v) =
        (u i • EuclideanSpace.basisFun (Fin m) ℂ i) ⊗ₜ[ℂ] v := fun i => by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp_rw [this]
    rw [← TensorProduct.sum_tmul]
    congr 1
    have := (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr u
    simpa using this.symm
  | add x y hx hy =>
    simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← hx, ← hy]

lemma tensor_ext {X : Type*} [AddCommGroup X] [Module ℂ X] (f g : (EuclideanSpace ℂ (Fin m) ⊗[ℂ] V) →ₗ[ℂ] X)
    (h : ∀ j v, f (EuclideanSpace.basisFun (Fin m) ℂ j ⊗ₜ[ℂ] v) = g (EuclideanSpace.basisFun (Fin m) ℂ j ⊗ₜ[ℂ] v)) :
    f = g := by
  apply TensorProduct.ext'
  intro u v
  have hu := (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr u
  rw [← hu]
  simp_rw [TensorProduct.sum_tmul, map_sum]
  simp_rw [← TensorProduct.smul_tmul', map_smul, h]

end T

section U
variable {G H K : Type*} [Group G] [AddCommGroup H] [Module ℂ H] [Fintype K] [DecidableEq K]
  (m : K → ℕ) (V : K → Type*) [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]

noncomputable def singL (l : K) :
    (EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) →ₗ[ℂ] IrrepSum m V :=
  (WithLp.linearEquiv 2 ℂ (∀ k, EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k)).symm.toLinearMap ∘ₗ
    LinearMap.single ℂ (fun k => EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k) l

lemma singL_apply (l : K) (z : EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) :
    singL m V l z = PiLp.single 2 l z := rfl

noncomputable def evalL (k : K) : IrrepSum m V →ₗ[ℂ] (EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k) :=
  (LinearMap.proj k) ∘ₗ (WithLp.linearEquiv 2 ℂ (∀ k, EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k)).toLinearMap

lemma evalL_apply (k : K) (y : IrrepSum m V) : evalL m V k y = y k := rfl

lemma irrepSum_decomp (y : IrrepSum m V) : y = ∑ l, PiLp.single 2 l (y l) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne' hl]
  · simp


lemma commutant_core [∀ k, FiniteDimensional ℂ (V k)]
    (U : Representation ℂ G H) (ρ : ∀ k, Representation ℂ G (V k)) (Φ : H ≃ₗ[ℂ] IrrepSum m V)
    (hirr : ∀ k, (ρ k).IsIrreducible) (hine : ∀ k l, k ≠ l → ¬ AreEquivalent (ρ k) (ρ l))
    (hint : ∀ g x k, Φ (U g x) k = TensorProduct.map LinearMap.id (ρ k g) (Φ x k))
    (T : Module.End ℂ H) (hT : ∀ g x, T (U g x) = U g (T x)) :
    ∃ B : ∀ k, Module.End ℂ (EuclideanSpace ℂ (Fin (m k))),
      ∀ x k, Φ (T x) k = TensorProduct.map (B k) LinearMap.id (Φ x k) := by
  have hA : ∀ g l z, Φ (U g (Φ.symm (PiLp.single 2 l z))) =
      PiLp.single 2 l (TensorProduct.map LinearMap.id (ρ l g) z) := by
    intro g l z
    ext k
    rw [hint, LinearEquiv.apply_symm_apply]
    by_cases hk : k = l
    · subst hk; simp
    · rw [PiLp.single_eq_of_ne 2 hk, PiLp.single_eq_of_ne 2 hk]; simp
  let P : ∀ k l, (EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) →ₗ[ℂ] (EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k) :=
    fun k l => evalL m V k ∘ₗ Φ.toLinearMap ∘ₗ T ∘ₗ Φ.symm.toLinearMap ∘ₗ singL m V l
  have hPdef : ∀ k l z, P k l z = Φ (T (Φ.symm (PiLp.single 2 l z))) k := fun k l z => rfl
  have hP : ∀ k l g z, P k l (TensorProduct.map LinearMap.id (ρ l g) z) =
      TensorProduct.map LinearMap.id (ρ k g) (P k l z) := by
    intro k l g z
    rw [hPdef, hPdef]
    have h1 : Φ.symm (PiLp.single 2 l (TensorProduct.map LinearMap.id (ρ l g) z)) =
        U g (Φ.symm (PiLp.single 2 l z)) := by
      rw [LinearEquiv.symm_apply_eq, ← hA]
    rw [h1, hT, hint]
  let Q : ∀ k l (i : Fin (m k)) (j : Fin (m l)), V l →ₗ[ℂ] V k := fun k l i j =>
    piP (V k) (m k) i ∘ₗ P k l ∘ₗ TensorProduct.mk ℂ _ _ (EuclideanSpace.basisFun (Fin (m l)) ℂ j)
  have hQ : ∀ k l i j g v, Q k l i j (ρ l g v) = ρ k g (Q k l i j v) := by
    intro k l i j g v
    simp only [Q, LinearMap.comp_apply, TensorProduct.mk_apply]
    have : (EuclideanSpace.basisFun (Fin (m l)) ℂ j) ⊗ₜ[ℂ] (ρ l g v) =
        TensorProduct.map LinearMap.id (ρ l g) ((EuclideanSpace.basisFun (Fin (m l)) ℂ j) ⊗ₜ[ℂ] v) := by
      simp
    rw [this, hP, piP_map]
  have hQ0 : ∀ k l, k ≠ l → ∀ i j, Q k l i j = 0 := fun k l hkl i j =>
    schur_zero (ρ l) (ρ k) (hirr l) (hirr k) (hine l k hkl.symm) _ (hQ k l i j)
  have hQs : ∀ k i j, ∃ c : ℂ, Q k k i j = c • LinearMap.id := fun k i j =>
    schur_scalar (ρ k) (hirr k) _ (hQ k k i j)
  choose c hc using hQs
  let B : ∀ k, Module.End ℂ (EuclideanSpace ℂ (Fin (m k))) := fun k =>
    (EuclideanSpace.basisFun (Fin (m k)) ℂ).toBasis.constr ℂ
      (fun j => ∑ i, c k i j • EuclideanSpace.basisFun (Fin (m k)) ℂ i)
  have hB : ∀ k j, B k (EuclideanSpace.basisFun (Fin (m k)) ℂ j) =
      ∑ i, c k i j • EuclideanSpace.basisFun (Fin (m k)) ℂ i := by
    intro k j
    have := Module.Basis.constr_basis (EuclideanSpace.basisFun (Fin (m k)) ℂ).toBasis ℂ
      (fun j => ∑ i, c k i j • EuclideanSpace.basisFun (Fin (m k)) ℂ i) j
    simpa [B] using this
  have hPne : ∀ k l, k ≠ l → P k l = 0 := by
    intro k l hkl
    apply tensor_ext
    intro j v
    rw [tensor_expand (P k l _)]
    have : ∀ i, piP (V k) (m k) i (P k l (EuclideanSpace.basisFun (Fin (m l)) ℂ j ⊗ₜ[ℂ] v)) = 0 := by
      intro i
      have := LinearMap.congr_fun (hQ0 k l hkl i j) v
      simpa [Q] using this
    simp only [this, TensorProduct.tmul_zero, Finset.sum_const_zero, LinearMap.zero_apply]
  have hPkk : ∀ k, P k k = TensorProduct.map (B k) LinearMap.id := by
    intro k
    apply tensor_ext
    intro j v
    rw [tensor_expand (P k k _)]
    have : ∀ i, piP (V k) (m k) i (P k k (EuclideanSpace.basisFun (Fin (m k)) ℂ j ⊗ₜ[ℂ] v)) = c k i j • v := by
      intro i
      have := LinearMap.congr_fun (hc k i j) v
      simpa [Q] using this
    simp_rw [this]
    rw [TensorProduct.map_tmul, hB, LinearMap.id_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  refine ⟨B, fun x k => ?_⟩
  have h1 : Φ (T x) k = ∑ l, P k l (Φ x l) := by
    have e1 : T x = ∑ l, T (Φ.symm (PiLp.single 2 l (Φ x l))) := by
      calc T x = T (Φ.symm (Φ x)) := by simp
        _ = T (Φ.symm (∑ l, PiLp.single 2 l (Φ x l))) := by rw [← irrepSum_decomp m V (Φ x)]
        _ = _ := by simp only [map_sum]
    rw [e1, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h1, Finset.sum_eq_single k, hPkk]
  · intro l _ hl
    rw [hPne k l (Ne.symm hl)]; rfl
  · simp


lemma map_comm_aux {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (B : Module.End ℂ (EuclideanSpace ℂ (Fin m))) (f : Module.End ℂ V)
    (z : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V) :
    TensorProduct.map B LinearMap.id (TensorProduct.map LinearMap.id f z) =
      TensorProduct.map LinearMap.id f (TensorProduct.map B LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add x y hx hy => simp [hx, hy]

lemma commutant_converse [DecidableEq K]
    (U : Representation ℂ G H) (ρ : ∀ k, Representation ℂ G (V k)) (Φ : H ≃ₗ[ℂ] IrrepSum m V)
    (hint : ∀ g x k, Φ (U g x) k = TensorProduct.map LinearMap.id (ρ k g) (Φ x k))
    (T : Module.End ℂ H) (B : ∀ k, Module.End ℂ (EuclideanSpace ℂ (Fin (m k))))
    (hB : ∀ x k, Φ (T x) k = TensorProduct.map (B k) LinearMap.id (Φ x k)) :
    ∀ g x, T (U g x) = U g (T x) := by
  intro g x
  apply Φ.injective
  ext k
  rw [hB, hint, hint, hB]
  exact map_comm_aux (B k) (ρ k g) _

end U
end E151

open E151 in
theorem solution {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : Representation ℂ G H)
    (hU : IsUnitaryRep U) :
    (∃ (n : ℕ) (m d : Fin n → ℕ)
        (ρ : ∀ k, Representation ℂ G (EuclideanSpace ℂ (Fin (d k))))
        (Φ : H ≃ₗᵢ[ℂ] IrrepSum m fun k => EuclideanSpace ℂ (Fin (d k))),
        (∀ k, 1 ≤ m k) ∧ IsIrrepDecomposition U m (fun k => EuclideanSpace ℂ (Fin (d k))) ρ
          Φ.toLinearEquiv) ∧
    ∀ {K : Type*} [Fintype K] (m : K → ℕ) (V : K → Type*) [∀ k, NormedAddCommGroup (V k)]
      [∀ k, InnerProductSpace ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
      (ρ : ∀ k, Representation ℂ G (V k)) (Φ : H ≃ₗ[ℂ] IrrepSum m V),
      IsIrrepDecomposition U m V ρ Φ →
      ∀ T : Module.End ℂ H, T ∈ commutant (groupAlgebra U) ↔
        ∃ B : ∀ k, Module.End ℂ (EuclideanSpace ℂ (Fin (m k))),
          ∀ (x : H) (k : K), Φ (T x) k = TensorProduct.map (B k) LinearMap.id (Φ x k) := by
  refine ⟨exists_irrep U hU, ?_⟩
  intro K _ m V _ _ _ ρ Φ hdec T
  classical
  rw [commutant_iff_comm]
  constructor
  · intro hT
    exact commutant_core m V U ρ Φ hdec.irreducible hdec.inequivalent hdec.intertwines T hT
  · rintro ⟨B, hB⟩
    exact commutant_converse m V U ρ Φ hdec.intertwines T B hB
