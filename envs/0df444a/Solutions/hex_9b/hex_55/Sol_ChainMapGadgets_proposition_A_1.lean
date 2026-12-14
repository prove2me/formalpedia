-- Prove2me | solution 1 for ChainMapGadgets.proposition_A_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:44:01.884624+00:00
-- url     : https://prove2.me/submissions/cdc1b4e5-ec60-4d5a-99da-5226f6df4e2f

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_9b556e95

/-! ### Copied from the accepted Proposition 2.2 solution -/

theorem lift_aux {K : Type*} [CommRing K] {m k l : Type*} [Fintype k]
    (P : Matrix m k K) (Q : Matrix m l K)
    (h : ∀ j, ∃ w, P *ᵥ w = fun i => Q i j) : ∃ X : Matrix k l K, P * X = Q := by
  choose w hw using h
  refine ⟨Matrix.of fun i j => w j i, ?_⟩
  ext i j
  have := congrFun (hw j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

theorem factor_aux {K : Type*} [Field K] {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (R : Matrix p n K) (S : Matrix q n K)
    (h : LinearMap.ker (mulVecLin R) ≤ LinearMap.ker (mulVecLin S)) :
    ∃ Y : Matrix q p K, S = Y * R := by
  let f := mulVecLin R
  let φ : LinearMap.range f →ₗ[K] (q → K) :=
    ((LinearMap.ker f).liftQ (mulVecLin S) h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  have key := congrArg (fun F => F ⟨f v, LinearMap.mem_range_self f v⟩) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at key
  rw [LinearMap.comp_apply, show (toLin' R) v = f v from rfl, key]
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

theorem prop22 (A B : CSSCode) (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    γ1 ∈ Hom1 B A ↔
      (B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ∧
        B.cycles.map (mulVecLin γ1) ≤ A.cycles) := by
  constructor
  · rw [Hom1, Submodule.mem_map]
    rintro ⟨⟨γ2, γ1', γ0⟩, ⟨h1, h2⟩, hγ⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply] at hγ h1 h2
    subst hγ
    constructor
    · rintro _ ⟨v, ⟨w, rfl⟩, rfl⟩
      refine ⟨γ2 *ᵥ w, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec, h1]
    · rintro _ ⟨v, hv, rfl⟩
      simp only [CSSCode.cycles, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      rw [mulVec_mulVec, h2, ← mulVec_mulVec, hv, mulVec_zero]
  · rintro ⟨h9, h10⟩
    obtain ⟨γ2, hγ2⟩ : ∃ X, A.HZᵀ * X = γ1 * B.HZᵀ := by
      apply lift_aux
      intro j
      have hmem : γ1 *ᵥ (B.HZᵀ *ᵥ Pi.single j 1) ∈ A.boundaries :=
        h9 (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))
      obtain ⟨w, hw⟩ := hmem
      refine ⟨w, ?_⟩
      rw [mulVecLin_apply] at hw
      rw [hw, mulVec_mulVec, mulVec_single_one]
      rfl
    obtain ⟨γ0, hγ0⟩ : ∃ Y, A.HX * γ1 = Y * B.HX := by
      apply factor_aux
      intro v hv
      have hmem : γ1 *ᵥ v ∈ A.cycles := h10 (Submodule.mem_map_of_mem hv)
      simp only [CSSCode.cycles, LinearMap.mem_ker, mulVecLin_apply] at hmem ⊢
      rw [← mulVec_mulVec, hmem]
    rw [Hom1, Submodule.mem_map]
    exact ⟨⟨γ2, γ1, γ0⟩, ⟨hγ2, hγ0⟩, rfl⟩

/-! ### Dimension of spaces of flag-preserving linear maps -/

section Flag

variable {K : Type*} [Field K]

lemma finrank_comap_surj {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (φ : X →ₗ[K] Y) (hφ : Function.Surjective φ)
    (P : Submodule K Y) :
    Module.finrank K (P.comap φ) = Module.finrank K P + Module.finrank K (LinearMap.ker φ) := by
  let ψ : P.comap φ →ₗ[K] P := φ.restrict (fun x hx => hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨⟨x, hy⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hψ, finrank_top] at h1
  rw [← h1]
  congr 1
  rw [LinearMap.ker_restrict]
  exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap φ))

lemma finrank_map_inj {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (φ : X →ₗ[K] Y) (hφ : Function.Injective φ)
    (P : Submodule K X) :
    Module.finrank K (P.map φ) = Module.finrank K P :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hφ P)).symm

/-- restriction of linear maps to a subspace of the domain -/
abbrev res {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : Submodule K V) : (V →ₗ[K] W) →ₗ[K] (P →ₗ[K] W) :=
  LinearMap.lcomp K W P.subtype

/-- composition with the inclusion of a subspace of the codomain -/
abbrev co {X W : Type*} [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]
    (Q : Submodule K W) : (X →ₗ[K] Q) →ₗ[K] (X →ₗ[K] W) :=
  LinearMap.compRight K Q.subtype

lemma res_surj {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : Submodule K V) : Function.Surjective (res (W := W) P) := by
  intro g
  obtain ⟨f, hf⟩ := LinearMap.exists_extend g
  exact ⟨f, hf⟩

lemma co_inj {X W : Type*} [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]
    (Q : Submodule K W) : Function.Injective (co (X := X) Q) := by
  intro g h hgh
  ext x
  have := LinearMap.congr_fun hgh x
  simpa using this

lemma finrank_ker_res {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (P : Submodule K V) :
    Module.finrank K (LinearMap.ker (res (W := W) P)) + Module.finrank K P * Module.finrank K W =
      Module.finrank K V * Module.finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (res (W := W) P)
  rw [LinearMap.range_eq_top.2 (res_surj P), finrank_top, Module.finrank_linearMap,
    Module.finrank_linearMap] at h
  omega

/-- The space `{f | f(V₁) ⊆ W₁, f(V₂) ⊆ W₂}` written as iterated comaps/maps. -/
def flagSub {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (V1 V2 : Submodule K V) (W1 W2 : Submodule K W) : Submodule K (V →ₗ[K] W) :=
  ((((⊤ : Submodule K ((V1.comap V2.subtype) →ₗ[K] (W1.comap W2.subtype))).map
      (co (W1.comap W2.subtype))).comap (res (V1.comap V2.subtype))).map (co W2)).comap (res V2)

lemma mem_flagSub {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (V1 V2 : Submodule K V) (W1 W2 : Submodule K W) (hV : V1 ≤ V2)
    (f : V →ₗ[K] W) :
    f ∈ flagSub V1 V2 W1 W2 ↔ (V1.map f ≤ W1 ∧ V2.map f ≤ W2) := by
  constructor
  · intro hf
    obtain ⟨g, hg, hgf⟩ := hf
    obtain ⟨h, -, hhg⟩ := hg
    constructor
    · rintro _ ⟨v, hv, rfl⟩
      have e1 : f v = (g ⟨v, hV hv⟩ : W) := by
        have := LinearMap.congr_fun hgf ⟨v, hV hv⟩
        simp at this
        exact this.symm
      have e2 : (g ⟨v, hV hv⟩ : W2) = (h ⟨⟨v, hV hv⟩, hv⟩ : W2) := by
        have := LinearMap.congr_fun hhg ⟨⟨v, hV hv⟩, hv⟩
        simp at this
        exact this.symm
      rw [e1, e2]
      exact (h ⟨⟨v, hV hv⟩, hv⟩).2
    · rintro _ ⟨v, hv, rfl⟩
      have := LinearMap.congr_fun hgf ⟨v, hv⟩
      simp at this
      rw [← this]
      exact (g ⟨v, hv⟩).2
  · rintro ⟨h1, h2⟩
    let g : V2 →ₗ[K] W2 :=
      (f.comp V2.subtype).codRestrict W2 (fun v => h2 ⟨v.1, v.2, rfl⟩)
    let h : (V1.comap V2.subtype) →ₗ[K] (W1.comap W2.subtype) :=
      (g.comp (V1.comap V2.subtype).subtype).codRestrict _ (fun v => h1 ⟨v.1.1, v.2, rfl⟩)
    refine ⟨g, ⟨h, Submodule.mem_top, ?_⟩, ?_⟩
    · ext v
      rfl
    · ext v
      rfl

lemma finrank_flagSub {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (V1 V2 : Submodule K V) (W1 W2 : Submodule K W) (hV : V1 ≤ V2) (hW : W1 ≤ W2) :
    Module.finrank K (flagSub V1 V2 W1 W2) + Module.finrank K V1 * Module.finrank K W2 +
        Module.finrank K V2 * Module.finrank K W =
      Module.finrank K V1 * Module.finrank K W1 + Module.finrank K V2 * Module.finrank K W2 +
        Module.finrank K V * Module.finrank K W := by
  have e1 : Module.finrank K (V1.comap V2.subtype) = Module.finrank K V1 :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hV)
  have e2 : Module.finrank K (W1.comap W2.subtype) = Module.finrank K W1 :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hW)
  unfold flagSub
  rw [finrank_comap_surj _ (res_surj _), finrank_map_inj _ (co_inj _),
    finrank_comap_surj _ (res_surj _), finrank_map_inj _ (co_inj _), finrank_top,
    Module.finrank_linearMap, e1, e2]
  have k1 := finrank_ker_res (W := W) V2
  have k2 := finrank_ker_res (V := V2) (W := W2) (V1.comap V2.subtype)
  rw [e1] at k2
  omega

end Flag

/-! ### CSS code dimension bookkeeping -/

lemma bd_le_cyc (Q : CSSCode) : Q.boundaries ≤ Q.cycles := by
  rintro _ ⟨w, rfl⟩
  simp only [CSSCode.cycles, LinearMap.mem_ker, mulVecLin_apply]
  rw [mulVec_mulVec, Q.orth, zero_mulVec]

lemma finrank_H1 (Q : CSSCode) :
    Module.finrank (ZMod 2) Q.H1 + Module.finrank (ZMod 2) Q.boundaries =
      Module.finrank (ZMod 2) Q.cycles := by
  have h := Submodule.finrank_quotient_add_finrank (Q.boundaries.comap Q.cycles.subtype)
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (bd_le_cyc Q))] at h
  exact h

lemma rank_add_cyc (Q : CSSCode) : Q.HX.rank + Module.finrank (ZMod 2) Q.cycles = Q.n := by
  have h := LinearMap.finrank_range_add_finrank_ker (mulVecLin Q.HX)
  rw [Module.finrank_fin_fun] at h
  exact h

end P2M_9b556e95

open P2M_9b556e95 in
theorem solution (A B : CSSCode) :
    (∀ (LA TA : Submodule (ZMod 2) (Fin A.n → ZMod 2))
        (LB TB : Submodule (ZMod 2) (Fin B.n → ZMod 2)),
        Disjoint A.boundaries LA → A.boundaries ⊔ LA = A.cycles → IsCompl A.cycles TA →
        Disjoint B.boundaries LB → B.boundaries ⊔ LB = B.cycles → IsCompl B.cycles TB →
        ∀ γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2),
          γ1 ∈ Hom1 B A ↔
            (B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ⊔ TA ∧
              B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ⊔ LA ∧
              LB.map (mulVecLin γ1) ≤ A.boundaries ⊔ LA)) ∧
      Module.finrank (ZMod 2) (Hom1 B A) =
        Module.finrank (ZMod 2) A.boundaries * Module.finrank (ZMod 2) B.boundaries +
          Module.finrank (ZMod 2) B.H1 *
            (Module.finrank (ZMod 2) A.boundaries + Module.finrank (ZMod 2) A.H1) +
          B.HX.rank * A.n := by
  refine ⟨?_, ?_⟩
  · intro LA TA LB TB _ hA2 hA3 _ hB2 _ γ1
    rw [prop22]
    have hBA : A.boundaries ≤ A.cycles := hA2 ▸ le_sup_left
    have key : (A.boundaries ⊔ TA) ⊓ (A.boundaries ⊔ LA) = A.boundaries := by
      rw [hA2, sup_inf_assoc_of_le TA hBA, inf_comm, hA3.inf_eq_bot, sup_bot_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans le_sup_left, h1.trans le_sup_left, ?_⟩
      rw [hA2]
      refine le_trans (Submodule.map_mono ?_) h2
      rw [← hB2]
      exact le_sup_right
    · rintro ⟨h1, h2, h3⟩
      have hb : B.boundaries.map (mulVecLin γ1) ≤ A.boundaries := key ▸ le_inf h1 h2
      refine ⟨hb, ?_⟩
      rw [← hB2, Submodule.map_sup, ← hA2]
      exact sup_le (hb.trans le_sup_left) h3
  · have hHom : Hom1 B A = (flagSub B.boundaries B.cycles A.boundaries A.cycles).comap
        (Matrix.toLin' : Matrix (Fin A.n) (Fin B.n) (ZMod 2) ≃ₗ[ZMod 2] _).toLinearMap := by
      ext γ
      rw [Submodule.mem_comap, mem_flagSub _ _ _ _ (bd_le_cyc B), prop22]
      rfl
    have hfr : Module.finrank (ZMod 2) (Hom1 B A) =
        Module.finrank (ZMod 2) (flagSub B.boundaries B.cycles A.boundaries A.cycles) := by
      rw [hHom, finrank_comap_surj _ (Matrix.toLin' :
        Matrix (Fin A.n) (Fin B.n) (ZMod 2) ≃ₗ[ZMod 2] _).surjective, LinearEquiv.ker,
        finrank_bot, add_zero]
    have hF := finrank_flagSub (K := ZMod 2) B.boundaries B.cycles A.boundaries A.cycles
      (bd_le_cyc B) (bd_le_cyc A)
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hF
    rw [hfr]
    have hA1 := finrank_H1 A
    have hB1 := finrank_H1 B
    have hBr := rank_add_cyc B
    generalize Module.finrank (ZMod 2) (flagSub B.boundaries B.cycles A.boundaries A.cycles) = F
      at hF ⊢
    generalize Module.finrank (ZMod 2) A.boundaries = bA at hF hA1 ⊢
    generalize Module.finrank (ZMod 2) B.boundaries = bB at hF hB1 ⊢
    generalize Module.finrank (ZMod 2) A.cycles = zA at hF hA1 ⊢
    generalize Module.finrank (ZMod 2) B.cycles = zB at hF hB1 hBr ⊢
    generalize Module.finrank (ZMod 2) A.H1 = kA at hA1 ⊢
    generalize Module.finrank (ZMod 2) B.H1 = kB at hB1 ⊢
    generalize B.HX.rank = rB at hBr ⊢
    subst hA1 hB1
    rw [← hBr] at hF
    have key : F + (bB * (kA + bA) + (kB + bB) * A.n) =
        (bA * bB + kB * (bA + kA) + rB * A.n) + (bB * (kA + bA) + (kB + bB) * A.n) := by
      have : F + (bB * (kA + bA) + (kB + bB) * A.n) =
          bB * bA + (kB + bB) * (kA + bA) + (rB + (kB + bB)) * A.n := by
        rw [← hF]
        ring
      rw [this]
      ring
    omega
