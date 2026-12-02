-- Prove2me | solution 1 for SymCircMM.lemma_4_8_utility_le_orbit
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:34:07.950676+00:00
-- url     : https://prove2.me/submissions/ed22bf8d-e175-4828-ba54-6742543cfca5

import Mathlib
import Definitions.hex_83.hex_fd.Def_SymCircMM_util
import Theorems.hex_0e.hex_62.Thm_SymCircMM_proposition_3_4_index_bound

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymCircMM.Dev.Lem48

open SymCircMM

section General

variable {G k V W : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem equiv_apply {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (g : G) (v : V) : φ (ρ g v) = σ g (φ v) :=
  Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v

/-- Duals of equivalent representations are equivalent. -/
noncomputable def dualEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : σ.dual.Equiv ρ.dual :=
  Representation.Equiv.mk φ.toLinearEquiv.dualMap (by
    intro g
    ext f v
    have := equiv_apply φ g⁻¹ v
    simp [Representation.dual_apply, Module.Dual.transpose_apply, this])

/-- Double dual. -/
noncomputable def doubleDual [FiniteDimensional k V] (ρ : Representation k G V) :
    ρ.Equiv ρ.dual.dual :=
  Representation.Equiv.mk (Module.evalEquiv k V) (by
    intro g
    ext v f
    simp [Representation.dual_apply, Module.Dual.transpose_apply])


theorem dual_irred [FiniteDimensional k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have := h
  have hnt : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim _ _
  have key : ∀ S : Subrepresentation ρ.dual, S = ⊥ ∨ S = ⊤ := by
    intro S
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.dualCoannihilator
        apply_mem_toSubmodule := by
          intro g v hv
          rw [Submodule.mem_dualCoannihilator] at hv ⊢
          intro f hf
          have := hv _ (S.apply_mem_toSubmodule g⁻¹ hf)
          simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with h1 | h1
    · right
      have h3 : S.toSubmodule.dualCoannihilator = ⊥ := by
        have : T.toSubmodule = ⊥ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), h3]
      simp only [Submodule.dualAnnihilator_bot]
      rfl
    · left
      have h3 : S.toSubmodule.dualCoannihilator = ⊤ := by
        have : T.toSubmodule = ⊤ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      ext f
      show f ∈ S.toSubmodule ↔ f ∈ (⊥ : Submodule k _)
      rw [Submodule.mem_bot]
      constructor
      · intro hf
        ext v
        have : v ∈ S.toSubmodule.dualCoannihilator := by rw [h3]; trivial
        exact (Submodule.mem_dualCoannihilator _).1 this f hf
      · rintro rfl; exact S.toSubmodule.zero_mem
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := key }
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  by_contra hcon
  push Not at hcon
  have h0 : (⊥ : Subrepresentation ρ.dual) = ⊤ := hcon _ _
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k ha
  have hfm : f ∈ (⊤ : Subrepresentation ρ.dual).toSubmodule := trivial
  rw [← h0] at hfm
  apply hf
  have : f = 0 := hfm
  rw [this]; rfl


end General

section Main

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {G : Subgroup (Equiv.Perm ι)}

theorem isotypic_induction (W : Subrepresentation (permRep F G)) (Q : (ι → F) → Prop)
    (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hX : ∀ X : Subrepresentation (permRep F G),
      Nonempty (X.toRepresentation.Equiv W.toRepresentation) → ∀ x ∈ X, Q x)
    (x : ι → F) (hx : x ∈ isotypic W) : Q x := by
  unfold isotypic at hx
  refine Submodule.iSup_induction (motive := Q) _ hx ?_ h0 hadd
  intro X y hy
  refine Submodule.iSup_induction (motive := Q) _ hy ?_ h0 hadd
  intro e z hz
  exact hX X e z hz

/-- Row embedding. -/
def Ea (a : ι) : (ι → F) →ₗ[F] Matrix ι ι F where
  toFun x := Matrix.of fun b j => if b = a then x j else 0
  map_add' x y := by ext b j; by_cases h : b = a <;> simp [h]
  map_smul' c x := by ext b j; by_cases h : b = a <;> simp [h]

theorem sum_Ea (X : Matrix ι ι F) : ∑ a, Ea a (X a) = X := by
  ext b j
  simp [Ea, Matrix.sum_apply]

theorem colPerm_Ea (σ : Equiv.Perm ι) (a : ι) (x : ι → F) :
    colPerm σ (Ea a x) = Ea a (fun j => x (σ j)) := by
  ext b j
  change (Matrix.of fun b j => if b = a then x j else 0) b (σ j) = _
  by_cases h : b = a <;> simp [Ea, h]

theorem key {M : Type} [MulAction G M] (L : M → Module.Dual F (Matrix ι ι F))
    (hL : ∀ (σ : G) (m : M), L (σ • m) = (L m).comp (colPerm (σ : Equiv.Perm ι)))
    (m : M) (W : Subrepresentation (permRep F G)) (X : Matrix ι ι F)
    (hX : X ∈ rowsIn (isotypic W)) (hne : L m X ≠ 0) :
    ∃ u : Module.Dual F W.toSubmodule, u ≠ 0 ∧
      ∀ h ∈ MulAction.stabilizer G m, W.toRepresentation.dual h u = u := by
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, L m (Ea a (X a)) ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [← map_sum, sum_Ea]; exact hne
  let ℓ : (ι → F) →ₗ[F] F := (L m).comp (Ea a)
  have hℓ : ∀ h ∈ MulAction.stabilizer G m, ∀ x, ℓ (permRep F G h x) = ℓ x := by
    intro h hh x
    have hh' : h⁻¹ ∈ MulAction.stabilizer G m := inv_mem hh
    have h1 := hL h⁻¹ m
    rw [MulAction.mem_stabilizer_iff.1 hh'] at h1
    have h2 := congrArg (fun f => f (Ea a x)) h1
    simp only [LinearMap.comp_apply] at h2
    rw [colPerm_Ea] at h2
    have h3 : (fun j => x (((h⁻¹ : G) : Equiv.Perm ι) j)) = permRep F G h x := by
      ext j; simp [permRep, LinearMap.funLeft]
    rw [h3] at h2
    exact h2.symm
  have hex : ∃ Xc : Subrepresentation (permRep F G),
      Nonempty (Xc.toRepresentation.Equiv W.toRepresentation) ∧ ∃ x ∈ Xc, ℓ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := isotypic_induction W (fun x => ℓ x = 0) (map_zero _)
      (fun a b ha hb => by simp [ha, hb])
      (fun Xc e x hx => by
        by_contra hx0
        exact absurd (hcon Xc e) (by simpa using ⟨x, hx, hx0⟩ )) (X a) (hX a)
    exact ha this
  obtain ⟨Xc, ⟨e⟩, x, hx, hx0⟩ := hex
  let u : Module.Dual F W.toSubmodule :=
    (ℓ.comp Xc.toSubmodule.subtype).comp e.symm.toLinearEquiv.toLinearMap
  have hu : ∀ y : Xc.toSubmodule, u (e y) = ℓ y := by
    intro y
    simp [u]
  refine ⟨u, ?_, ?_⟩
  · intro h0
    have := hu ⟨x, hx⟩
    rw [h0] at this
    exact hx0 this.symm
  · intro h hh
    ext w
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective w
    have e1 := equiv_apply e h⁻¹ y
    have e2 : (W.toRepresentation.dual h u) (e y) = u (W.toRepresentation h⁻¹ (e y)) := by
      simp [Representation.dual_apply, Module.Dual.transpose_apply]
    change (W.toRepresentation.dual h u) (e y) = u (e y)
    rw [e2, ← e1, hu]
    have := hℓ h⁻¹ (inv_mem hh) (y : ι → F)
    rw [hu y]
    exact this

end Main

end SymCircMM.Dev.Lem48

namespace SymCircMM

open scoped Classical in
open SymCircMM.Dev.Lem48 in
theorem chk_lemma_4_8_utility_le_orbit {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    {M : Type} [Fintype M] [MulAction G M] (L R : M → Module.Dual F (Matrix ι ι F))
    (hL : ∀ (σ : G) (m : M), L (σ • m) = (L m).comp (colPerm (σ : Equiv.Perm ι)))
    (hR : ∀ (σ : G) (m : M), R (σ • m) = (R m).comp (rowPerm (σ : Equiv.Perm ι)))
    {r : ℕ} (W W' : Fin r → Subrepresentation (permRep F G))
    (hW : ∀ s, (W s).toRepresentation.IsIrreducible)
    (hWW : ∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation))
    (hW' : ∀ s, Nonempty ((W' s).toRepresentation.Equiv (W s).toRepresentation.dual))
    (m : M) : util W W' L R m ≤ Nat.card (MulAction.orbit G m) := by
  set S : Finset (Fin r) := Finset.univ.filter (fun s => ∃ X ∈ rowsIn (isotypic (W s)),
      ∃ Y ∈ colsIn (isotypic (W' s)), gateForm L R m X Y ≠ 0) with hS
  have hutil : util W W' L R m = ∑ s ∈ S, Module.finrank F (W s).toSubmodule := by
    unfold util; rfl
  rw [hutil, Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  let e : S ≃ Fin S.card := S.equivFin
  have hfix : ∀ i : Fin S.card, ∃ u : Module.Dual F (W (e.symm i).1).toSubmodule, u ≠ 0 ∧
      ∀ h ∈ MulAction.stabilizer G m, (W (e.symm i).1).toRepresentation.dual h u = u := by
    intro i
    have hi := (Finset.mem_filter.1 (e.symm i).2).2
    obtain ⟨X, hX, Y, hY, hne⟩ := hi
    exact key L hL m (W (e.symm i).1) X hX (left_ne_zero_of_mul hne)
  have h34 := SymCircMM.proposition_3_4_index_bound (H := MulAction.stabilizer G m) hG (V := fun i : Fin S.card =>
      Module.Dual F (W (e.symm i).1).toSubmodule)
    (fun i => (W (e.symm i).1).toRepresentation.dual)
    (fun i => dual_irred (hW _))
    (by
      intro i j hij
      constructor
      intro φ
      have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h =>
        hij (e.symm.injective (Subtype.ext h))
      have ψ := (doubleDual (W (e.symm j).1).toRepresentation).trans
        ((dualEquiv φ).trans (doubleDual (W (e.symm i).1).toRepresentation).symm)
      exact (hWW _ _ hne.symm).false ψ)
    hfix
  refine le_trans (le_of_eq ?_) h34
  rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Subspace.dual_finrank_eq).symm

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_4_8_utility_le_orbit := @SymCircMM.chk_lemma_4_8_utility_le_orbit
