-- Prove2me | solution 1 for MinrankTW.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:22:55.57861+00:00
-- url     : https://prove2.me/submissions/a3574cbb-3ff8-419e-ad45-39f54235fca3

import Mathlib
import Definitions.hex_7d.hex_31.Def_MinrankTW_LinRel
import Definitions.hex_51.hex_11.Def_MinrankTW_relJoin
import Definitions.hex_3c.hex_e3.Def_MinrankTW_relOfBlocks

open MinrankTW Matrix

section
variable {F : Type} [Field F]

theorem l1_H {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] (S : Submodule F V) (f : V →ₗ[F] W) :
    Module.finrank F (S.map f) + Module.finrank F (S ⊓ LinearMap.ker f : Submodule F V) =
      Module.finrank F S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]

theorem l1_finrank_prod {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (p : Submodule F V) (q : Submodule F W) :
    Module.finrank F (p.prod q) = Module.finrank F p + Module.finrank F q := by
  rw [← Module.finrank_prod]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem l1_mem {ι κ β ρ : Type} [Fintype κ] [Fintype β]
    (A : Matrix ι κ F) (U : Matrix ι β F) (V : Matrix ρ κ F) (W : Matrix ρ β F)
    (x : β → F) (y : ρ → F) :
    (x, y) ∈ relOfBlocks A U V W ↔ ∃ x' : κ → F, A *ᵥ x' + U *ᵥ x = 0 ∧ y = V *ᵥ x' + W *ᵥ x := by
  unfold relOfBlocks
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x', x0⟩, h, h2⟩
    rw [LinearMap.mem_ker] at h
    simp only [LinearMap.prod_apply, Pi.prod, LinearMap.snd_apply, LinearMap.coprod_apply,
      Matrix.mulVecLin_apply, Prod.mk.injEq] at h h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨x', h, rfl⟩
  · rintro ⟨x', h, rfl⟩
    refine ⟨(x', x), ?_, ?_⟩
    · rw [LinearMap.mem_ker]; simpa using h
    · simp

/-- the triple-space equivalence -/
def l1e (a b c : Type) : (a ⊕ (b ⊕ c) → F) ≃ₗ[F] (a → F) × (b → F) × (c → F) where
  toFun w := (fun i => w (Sum.inl i), fun i => w (Sum.inr (Sum.inl i)),
    fun i => w (Sum.inr (Sum.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := Sum.elim t.1 (Sum.elim t.2.1 t.2.2)
  left_inv w := by
    funext i
    rcases i with i | i | i <;> rfl
  right_inv t := rfl

end

theorem solution {F : Type} [Field F] [Fintype F] {ι₁ κ₁ ι₂ κ₂ β ρ : Type} [Fintype ι₁] [Fintype κ₁]
    [Fintype ι₂] [Fintype κ₂] [Fintype β] [Fintype ρ]
    (A₁ : Matrix ι₁ κ₁ F) (U₁ : Matrix ι₁ β F) (V₁ : Matrix ρ κ₁ F) (W₁ W₂ : Matrix ρ β F)
    (V₂ : Matrix ρ κ₂ F) (U₂ : Matrix ι₂ β F) (A₂ : Matrix ι₂ κ₂ F) :
    ((fromBlocks A₁ (fromCols U₁ 0) (fromRows V₁ 0) (fromBlocks (W₁ + W₂) V₂ U₂ A₂)).rank : ℤ) =
      (A₁.rank : ℤ) + A₂.rank + Fintype.card β +
        Module.finrank F (relZero (relJoin (relOfBlocks A₁ U₁ V₁ W₁) (relOfBlocks A₂ U₂ V₂ W₂))) -
        Module.finrank F (relKer (relJoin (relOfBlocks A₁ U₁ V₁ W₁) (relOfBlocks A₂ U₂ V₂ W₂))) := by
  classical
  set M := fromBlocks A₁ (fromCols U₁ 0) (fromRows V₁ 0) (fromBlocks (W₁ + W₂) V₂ U₂ A₂) with hM
  set R := relJoin (relOfBlocks A₁ U₁ V₁ W₁) (relOfBlocks A₂ U₂ V₂ W₂) with hR
  have hj : ∀ x y, (x, y) ∈ R ↔ ∃ y₁ y₂, (x, y₁) ∈ relOfBlocks A₁ U₁ V₁ W₁ ∧
      (x, y₂) ∈ relOfBlocks A₂ U₂ V₂ W₂ ∧ y = y₁ + y₂ := fun x y => Iff.rfl
  -- the map Φ on triples
  let Φ : (κ₁ → F) × (β → F) × (κ₂ → F) →ₗ[F] (ι₁ → F) × (ρ → F) × (ι₂ → F) :=
    { toFun := fun t => (A₁ *ᵥ t.1 + U₁ *ᵥ t.2.1,
        V₁ *ᵥ t.1 + (W₁ + W₂) *ᵥ t.2.1 + V₂ *ᵥ t.2.2, U₂ *ᵥ t.2.1 + A₂ *ᵥ t.2.2)
      map_add' := fun s t => by
        simp only [Prod.fst_add, Prod.snd_add, mulVec_add, Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨by abel, by abel, by abel⟩
      map_smul' := fun r t => by
        simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply, Prod.smul_mk,
          smul_add] }
  have hΦ : ∀ t, Φ t = (A₁ *ᵥ t.1 + U₁ *ᵥ t.2.1,
        V₁ *ᵥ t.1 + (W₁ + W₂) *ᵥ t.2.1 + V₂ *ᵥ t.2.2, U₂ *ᵥ t.2.1 + A₂ *ᵥ t.2.2) := fun t => rfl
  have key : M.mulVecLin = ((l1e (F := F) ι₁ ρ ι₂).symm.toLinearMap ∘ₗ Φ) ∘ₗ
      (l1e (F := F) κ₁ β κ₂).toLinearMap := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    rw [hM, fromBlocks_mulVec, fromRows_mulVec, fromBlocks_mulVec,
      ← Sum.elim_comp_inl_inr (w ∘ Sum.inr), fromCols_mulVec_sumElim]
    funext i
    rcases i with i | i | i
    · simp [l1e, hΦ]; rfl
    · simp [l1e, hΦ, add_assoc]; rfl
    · simp [l1e, hΦ]; rfl
  have hrank : M.rank = Module.finrank F (LinearMap.range Φ) := by
    unfold Matrix.rank
    rw [key, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hT : Module.finrank F ((κ₁ → F) × (β → F) × (κ₂ → F)) =
      Fintype.card κ₁ + (Fintype.card β + Fintype.card κ₂) := by
    simp
  -- (a) projection to x
  let f : (κ₁ → F) × (β → F) × (κ₂ → F) →ₗ[F] (β → F) :=
    (LinearMap.fst F _ _) ∘ₗ (LinearMap.snd F _ _)
  have ha := l1_H (LinearMap.ker Φ) f
  have hker : (LinearMap.ker Φ).map f = relKer R := by
    ext x
    rw [Submodule.mem_map]
    change _ ↔ (x, (0 : ρ → F)) ∈ R
    rw [hj]
    constructor
    · rintro ⟨⟨x₁, x', x₂⟩, ht, rfl⟩
      rw [LinearMap.mem_ker, hΦ] at ht
      simp only [Prod.mk_eq_zero] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨V₁ *ᵥ x₁ + W₁ *ᵥ x', V₂ *ᵥ x₂ + W₂ *ᵥ x', (l1_mem ..).2 ⟨x₁, h1, rfl⟩,
        (l1_mem ..).2 ⟨x₂, by rw [add_comm]; exact h3, rfl⟩, ?_⟩
      rw [← h2, add_mulVec]; abel
    · rintro ⟨y₁, y₂, h1, h2, h0⟩
      obtain ⟨x₁, e1, rfl⟩ := (l1_mem ..).1 h1
      obtain ⟨x₂, e2, rfl⟩ := (l1_mem ..).1 h2
      refine ⟨(x₁, x, x₂), ?_, rfl⟩
      rw [LinearMap.mem_ker, hΦ]
      simp only [Prod.mk_eq_zero]
      refine ⟨e1, ?_, by rw [add_comm]; exact e2⟩
      rw [h0, add_mulVec]; abel
  -- (b)
  let g : (κ₁ → F) × (κ₂ → F) →ₗ[F] (ρ → F) := V₁.mulVecLin.coprod V₂.mulVecLin
  let S₂ : Submodule F ((κ₁ → F) × (κ₂ → F)) :=
    (LinearMap.ker A₁.mulVecLin).prod (LinearMap.ker A₂.mulVecLin)
  have hb := l1_H S₂ g
  have hzero : S₂.map g = relZero R := by
    ext y
    rw [Submodule.mem_map]
    change _ ↔ ((0 : β → F), y) ∈ R
    rw [hj]
    constructor
    · rintro ⟨⟨x₁, x₂⟩, ht, rfl⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 ht
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 h2
      dsimp only at h1 h2
      refine ⟨V₁ *ᵥ x₁, V₂ *ᵥ x₂, (l1_mem ..).2 ⟨x₁, by simp [h1], by simp⟩,
        (l1_mem ..).2 ⟨x₂, by simp [h2], by simp⟩, by simp [g]⟩
    · rintro ⟨y₁, y₂, h1, h2, rfl⟩
      obtain ⟨x₁, e1, rfl⟩ := (l1_mem ..).1 h1
      obtain ⟨x₂, e2, rfl⟩ := (l1_mem ..).1 h2
      simp only [mulVec_zero, add_zero] at e1 e2 ⊢
      exact ⟨(x₁, x₂), Submodule.mem_prod.2 ⟨LinearMap.mem_ker.2 e1, LinearMap.mem_ker.2 e2⟩,
        by simp [g]⟩
  -- (c)
  let ι : (κ₁ → F) × (κ₂ → F) →ₗ[F] (κ₁ → F) × (β → F) × (κ₂ → F) :=
    { toFun := fun p => (p.1, 0, p.2)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by simp }
  have hι : Function.Injective ι := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    change (a, (0 : β → F), b) = (a', (0 : β → F), b') at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  have hc : (LinearMap.ker Φ ⊓ LinearMap.ker f : Submodule F _) =
      (S₂ ⊓ LinearMap.ker g : Submodule F _).map ι := by
    ext ⟨x₁, x, x₂⟩
    rw [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, hΦ]
    simp only [Prod.mk_eq_zero]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have hx : x = 0 := h4
      subst hx
      simp only [mulVec_zero, add_zero, zero_add] at h1 h2 h3
      exact ⟨(x₁, x₂), ⟨Submodule.mem_prod.2 ⟨LinearMap.mem_ker.2 h1, LinearMap.mem_ker.2 h3⟩,
        LinearMap.mem_ker.2 (by simpa [g] using h2)⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨h13, h2⟩, h⟩
      change (a, (0 : β → F), b) = (x₁, x, x₂) at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨ea, hx, eb⟩ := h
      subst ea; subst eb; subst hx
      obtain ⟨h1, h3⟩ := Submodule.mem_prod.1 h13
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 h3
      dsimp only at h1 h3
      have h2 : g (a, b) = 0 := h2
      simp only [g, LinearMap.coprod_apply, Matrix.mulVecLin_apply] at h2
      refine ⟨⟨by simp [h1], by simp [h2], by simp [h3]⟩, rfl⟩
  have hcf : Module.finrank F (LinearMap.ker Φ ⊓ LinearMap.ker f : Submodule F _) =
      Module.finrank F (S₂ ⊓ LinearMap.ker g : Submodule F _) := by
    rw [hc]
    exact (Submodule.equivMapOfInjective ι hι _).finrank_eq.symm
  have hS₂ : Module.finrank F S₂ = Module.finrank F (LinearMap.ker A₁.mulVecLin) +
      Module.finrank F (LinearMap.ker A₂.mulVecLin) := l1_finrank_prod _ _
  have hA₁ := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
  have hA₂ := LinearMap.finrank_range_add_finrank_ker A₂.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hA₁ hA₂
  have r1 : A₁.rank = Module.finrank F (LinearMap.range A₁.mulVecLin) := rfl
  have r2 : A₂.rank = Module.finrank F (LinearMap.range A₂.mulVecLin) := rfl
  rw [hker] at ha
  rw [hzero] at hb
  omega
