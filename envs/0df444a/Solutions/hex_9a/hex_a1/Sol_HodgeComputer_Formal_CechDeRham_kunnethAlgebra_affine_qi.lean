-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethAlgebra_affine_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:16:20.415164+00:00
-- url     : https://prove2.me/submissions/227bc5b2-7dd8-47fa-b839-466e469ccf6c

import Definitions.hex_55.hex_f6.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAffine

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section AffineDeRhamKunnethProof

variable (K : Type u) [CommRing K]

private lemma deRhamModuleProj_of_ne {A : Type u} [CommRing A] [Algebra K A]
    (p q : ℕ) (h : q ≠ p) (x : deRhamModule K A q) :
    deRhamModuleProj K A p x.1 = 0 := by
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A) x.1) = 0
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq A (KaehlerDifferential K A) q x]
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (DirectSum.lof A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) q x) = 0
  rw [DirectSum.component.of, dite_eq_right_iff.mpr (fun e => absurd e h)]

section PushoutDeRham

variable (A B P : Type u) [CommRing A] [CommRing B] [CommRing P]
variable [Algebra K A] [Algebra K B] [Algebra K P]
variable [Algebra A P] [Algebra B P] [IsScalarTower K A P] [IsScalarTower K B P]
variable [Algebra.IsPushout K A B P]

/-- Forward map `(P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K]) →ₗ[P] Ω[P⁄K]` for a pushout `P ≃ A ⊗_K B`. -/
def kpFwd :
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) →ₗ[P]
      KaehlerDifferential K P :=
  ((KaehlerDifferential.map K K A P).liftBaseChange P).coprod
    ((KaehlerDifferential.map K K B P).liftBaseChange P)

omit [Algebra.IsPushout K A B P] in
lemma kpFwd_inl (p : P) (ω : KaehlerDifferential K A) :
    kpFwd K A B P (p ⊗ₜ[A] ω, 0) = p • KaehlerDifferential.map K K A P ω := by
  change ((KaehlerDifferential.map K K A P).liftBaseChange P) (p ⊗ₜ[A] ω) +
      ((KaehlerDifferential.map K K B P).liftBaseChange P) 0 = _
  rw [map_zero, add_zero, LinearMap.liftBaseChange_tmul]

omit [Algebra.IsPushout K A B P] in
lemma kpFwd_inr (p : P) (η : KaehlerDifferential K B) :
    kpFwd K A B P (0, p ⊗ₜ[B] η) = p • KaehlerDifferential.map K K B P η := by
  change ((KaehlerDifferential.map K K A P).liftBaseChange P) 0 +
      ((KaehlerDifferential.map K K B P).liftBaseChange P) (p ⊗ₜ[B] η) = _
  rw [map_zero, zero_add, LinearMap.liftBaseChange_tmul]

/-- The `A`-direction derivation `P → P ⊗[A] Ω[A⁄K]` (via `Ω[P⁄B] ≃ P ⊗[A] Ω[A⁄K]`). -/
def kpDerL : Derivation K P (P ⊗[A] KaehlerDifferential K A) :=
  haveI : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  { toLinearMap :=
      { toFun := fun p => (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
          (KaehlerDifferential.D B P p)
        map_add' := fun p₁ p₂ => by rw [map_add, map_add]
        map_smul' := fun k p => by
          rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz,
              IsScalarTower.algebraMap_apply K B P k, Derivation.map_algebraMap,
              smul_zero, add_zero, map_smul, ← IsScalarTower.algebraMap_apply K B P k,
              algebraMap_smul] }
    map_one_eq_zero' := by
      change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun p₁ p₂ => by
      change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P (p₁ * p₂)) =
        p₁ • (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P p₂) +
        p₂ • (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P p₁)
      rw [Derivation.leibniz, map_add, map_smul, map_smul] }

/-- The `B`-direction derivation `P → P ⊗[B] Ω[B⁄K]` (via `Ω[P⁄A] ≃ P ⊗[B] Ω[B⁄K]`). -/
def kpDerR : Derivation K P (P ⊗[B] KaehlerDifferential K B) :=
  { toLinearMap :=
      { toFun := fun p => (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
          (KaehlerDifferential.D A P p)
        map_add' := fun p₁ p₂ => by rw [map_add, map_add]
        map_smul' := fun k p => by
          rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz,
              IsScalarTower.algebraMap_apply K A P k, Derivation.map_algebraMap,
              smul_zero, add_zero, map_smul, ← IsScalarTower.algebraMap_apply K A P k,
              algebraMap_smul] }
    map_one_eq_zero' := by
      change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun p₁ p₂ => by
      change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P (p₁ * p₂)) =
        p₁ • (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P p₂) +
        p₂ • (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P p₁)
      rw [Derivation.leibniz, map_add, map_smul, map_smul] }

lemma kpDerL_A (a : A) :
    kpDerL K A B P (algebraMap A P a) = 1 ⊗ₜ[A] KaehlerDifferential.D K A a := by
  have : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
    (KaehlerDifferential.D B P (algebraMap A P a)) = _
  rw [LinearEquiv.symm_apply_eq, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

lemma kpDerL_B (b : B) : kpDerL K A B P (algebraMap B P b) = 0 := by
  have : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
    (KaehlerDifferential.D B P (algebraMap B P b)) = 0
  rw [Derivation.map_algebraMap, map_zero]

lemma kpDerR_A (a : A) : kpDerR K A B P (algebraMap A P a) = 0 := by
  change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
    (KaehlerDifferential.D A P (algebraMap A P a)) = 0
  rw [Derivation.map_algebraMap, map_zero]

lemma kpDerR_B (b : B) :
    kpDerR K A B P (algebraMap B P b) = 1 ⊗ₜ[B] KaehlerDifferential.D K B b := by
  change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
    (KaehlerDifferential.D A P (algebraMap B P b)) = _
  rw [LinearEquiv.symm_apply_eq, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

/-- Backward map `Ω[P⁄K] →ₗ[P] (P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K])`. -/
def kpBwd : KaehlerDifferential K P →ₗ[P]
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) :=
  (kpDerL K A B P).liftKaehlerDifferential.prod (kpDerR K A B P).liftKaehlerDifferential

lemma kpBwd_D (p : P) :
    kpBwd K A B P (KaehlerDifferential.D K P p) = (kpDerL K A B P p, kpDerR K A B P p) := by
  change ((kpDerL K A B P).liftKaehlerDifferential (KaehlerDifferential.D K P p),
      (kpDerR K A B P).liftKaehlerDifferential (KaehlerDifferential.D K P p)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]

lemma kpFwd_bwd_D_A (a : A) :
    kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P (algebraMap A P a))) =
      KaehlerDifferential.D K P (algebraMap A P a) := by
  rw [kpBwd_D, kpDerL_A, kpDerR_A, kpFwd_inl, one_smul, KaehlerDifferential.map_D]

lemma kpFwd_bwd_D_B (b : B) :
    kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P (algebraMap B P b))) =
      KaehlerDifferential.D K P (algebraMap B P b) := by
  rw [kpBwd_D, kpDerL_B, kpDerR_B, kpFwd_inr, one_smul, KaehlerDifferential.map_D]

lemma kpFwd_bwd : (kpFwd K A B P).comp (kpBwd K A B P) = LinearMap.id := by
  apply Derivation.liftKaehlerDifferential_unique
  refine Derivation.ext fun p => ?_
  change kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P p)) = KaehlerDifferential.D K P p
  obtain ⟨t, rfl⟩ := (Algebra.IsPushout.equiv K A B P).surjective p
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.IsPushout.equiv_tmul, Derivation.leibniz]
    simp only [map_add, map_smul, kpFwd_bwd_D_A, kpFwd_bwd_D_B]
  | add t₁ t₂ h1 h2 => simp only [map_add, h1, h2]

lemma kpBwd_fwd_inl (p : P) (ω : KaehlerDifferential K A) :
    kpBwd K A B P (kpFwd K A B P (p ⊗ₜ[A] ω, 0)) = (p ⊗ₜ[A] ω, 0) := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [kpFwd_inl, KaehlerDifferential.map_D, map_smul, kpBwd_D, kpDerL_A, kpDerR_A,
      Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | zero => rw [TensorProduct.tmul_zero, Prod.mk_zero_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have h : (p ⊗ₜ[A] (x + y), (0 : P ⊗[B] KaehlerDifferential K B)) =
        (p ⊗ₜ[A] x, 0) + (p ⊗ₜ[A] y, 0) := by
      rw [Prod.mk_add_mk, add_zero, TensorProduct.tmul_add]
    rw [h, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    have h : (p ⊗ₜ[A] (a • x), (0 : P ⊗[B] KaehlerDifferential K B)) =
        algebraMap A P a • (p ⊗ₜ[A] x, (0 : P ⊗[B] KaehlerDifferential K B)) := by
      rw [Prod.smul_mk, smul_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, Algebra.smul_def]
    rw [h, map_smul, map_smul, hx]

lemma kpBwd_fwd_inr (p : P) (η : KaehlerDifferential K B) :
    kpBwd K A B P (kpFwd K A B P (0, p ⊗ₜ[B] η)) = (0, p ⊗ₜ[B] η) := by
  have hmem : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [kpFwd_inr, KaehlerDifferential.map_D, map_smul, kpBwd_D, kpDerL_B, kpDerR_B,
      Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | zero => rw [TensorProduct.tmul_zero, Prod.mk_zero_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have h : ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] (x + y)) =
        (0, p ⊗ₜ[B] x) + (0, p ⊗ₜ[B] y) := by
      rw [Prod.mk_add_mk, add_zero, TensorProduct.tmul_add]
    rw [h, map_add, map_add, hx, hy]
  | smul b x _ hx =>
    have h : ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] (b • x)) =
        algebraMap B P b • ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] x) := by
      rw [Prod.smul_mk, smul_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, Algebra.smul_def]
    rw [h, map_smul, map_smul, hx]

lemma kpBwd_fwd : (kpBwd K A B P).comp (kpFwd K A B P) = LinearMap.id := by
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro p ω
    exact kpBwd_fwd_inl K A B P p ω
  · apply TensorProduct.AlgebraTensorModule.ext
    intro p η
    exact kpBwd_fwd_inr K A B P p η

/-- For a pushout `P ≃ A ⊗_K B`, Kähler differentials split as
`((P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K])) ≃ₗ[P] Ω[P⁄K]`. -/
def kaehlerPushoutEquiv :
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) ≃ₗ[P]
      KaehlerDifferential K P :=
  LinearEquiv.ofLinearMap (kpFwd K A B P) (kpBwd K A B P) (kpFwd_bwd K A B P) (kpBwd_fwd K A B P)

lemma kaehlerPushoutEquiv_inl (p : P) (ω : KaehlerDifferential K A) :
    kaehlerPushoutEquiv K A B P (p ⊗ₜ[A] ω, 0) = p • KaehlerDifferential.map K K A P ω :=
  kpFwd_inl K A B P p ω

lemma kaehlerPushoutEquiv_inr (p : P) (η : KaehlerDifferential K B) :
    kaehlerPushoutEquiv K A B P (0, p ⊗ₜ[B] η) = p • KaehlerDifferential.map K K B P η :=
  kpFwd_inr K A B P p η

/-- For a pushout `P ≃ A ⊗_K B`, any `A`-module `M` and `B`-module `N` satisfy
`(P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[K] M ⊗[K] N`. -/
def pushoutTensorEquiv (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] :
    (P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[K] M ⊗[K] N := by
  let e1 : (P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[P] (P ⊗[B] N) ⊗[P] (P ⊗[A] M) :=
    TensorProduct.comm P (P ⊗[A] M) (P ⊗[B] N)
  let e2 : (P ⊗[B] N) ⊗[P] (P ⊗[A] M) ≃ₗ[P] (P ⊗[B] N) ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A P P (P ⊗[B] N) M
  let e3 : (P ⊗[B] N) ⊗[A] M ≃ₗ[A] (A ⊗[K] N) ⊗[A] M :=
    TensorProduct.congr (Algebra.IsPushout.cancelBaseChange K A B P N) (LinearEquiv.refl A M)
  let e4 : (A ⊗[K] N) ⊗[A] M ≃ₗ[A] M ⊗[A] (A ⊗[K] N) :=
    TensorProduct.comm A (A ⊗[K] N) M
  let e5 : M ⊗[A] (A ⊗[K] N) ≃ₗ[A] M ⊗[K] N :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange K A A M N
  exact (e1.restrictScalars K).trans
    ((e2.restrictScalars K).trans
      ((e3.restrictScalars K).trans
        ((e4.restrictScalars K).trans (e5.restrictScalars K))))

lemma pushoutTensorEquiv_tmul (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] (m : M) (n : N) :
    pushoutTensorEquiv K A B P M N ((1 ⊗ₜ[A] m) ⊗ₜ[P] (1 ⊗ₜ[B] n)) = m ⊗ₜ[K] n := by
  simp [pushoutTensorEquiv]

lemma pushoutTensorEquiv_symm_tmul (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] (m : M) (n : N) :
    (pushoutTensorEquiv K A B P M N).symm (m ⊗ₜ[K] n) = (1 ⊗ₜ[A] m) ⊗ₜ[P] (1 ⊗ₜ[B] n) := by
  rw [LinearEquiv.symm_apply_eq, pushoutTensorEquiv_tmul]

/-- Full exterior-algebra Künneth equivalence `DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P`
for a pushout `P ≃ A ⊗_K B`, sending `x ⊗ₜ y ↦ ι₁(x) * ι₂(y)`. -/
def deRhamAlgPushoutEquiv :
    DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P :=
  (pushoutTensorEquiv K A B P (DeRhamAlg K A) (DeRhamAlg K B)).symm.trans
    (((TensorProduct.congr
        (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P).toLinearEquiv
        (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P).toLinearEquiv).trans
      ((GradedTensorProduct.of P
          (fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
          (fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B))).trans
        ((ExteriorAlgebra.prodEquivTensor P
            (P ⊗[A] KaehlerDifferential K A)
            (P ⊗[B] KaehlerDifferential K B)).symm.toLinearEquiv.trans
          (exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toLinearEquiv))).restrictScalars K)

lemma deRhamAlgPushoutEquiv_tmul (x : DeRhamAlg K A) (y : DeRhamAlg K B) :
    deRhamAlgPushoutEquiv K A B P (x ⊗ₜ[K] y) =
      deRhamAlgMap (IsScalarTower.toAlgHom K A P) x *
      deRhamAlgMap (IsScalarTower.toAlgHom K B P) y := by
  let eLeft : DeRhamAlg K A →ₐ[A] DeRhamAlg K P :=
    ((((exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toAlgHom.comp
      (ExteriorAlgebra.map (LinearMap.inl P
        (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))).comp
        (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P).toAlgHom).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : DeRhamAlg K A →ₐ[A] P ⊗[A] DeRhamAlg K A)
  let eRight : DeRhamAlg K B →ₐ[B] DeRhamAlg K P :=
    ((((exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toAlgHom.comp
      (ExteriorAlgebra.map (LinearMap.inr P
        (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))).comp
        (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P).toAlgHom).restrictScalars B).comp
      (Algebra.TensorProduct.includeRight : DeRhamAlg K B →ₐ[B] P ⊗[B] DeRhamAlg K B)
  have hL : eLeft x = deRhamAlgMap (IsScalarTower.toAlgHom K A P) x := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      have h1 : (1 : P) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a =
          algebraMap P (P ⊗[A] DeRhamAlg K A) (algebraMap A P a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inl P _ _)
            (ExteriorAlgebra.baseChangeEquiv A _ P ((1 : P) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a))) = _
      rw [h1, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι ω =>
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inl P _ _)
            (ExteriorAlgebra.baseChangeEquiv A _ P ((1 : P) ⊗ₜ[A] ExteriorAlgebra.ι A ω))) = _
      rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι, exteriorAlgebraEquiv_ι,
          LinearMap.inl_apply, kaehlerPushoutEquiv_inl, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩; rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro a u _ hu; rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul P a]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hR : eRight y = deRhamAlgMap (IsScalarTower.toAlgHom K B P) y := by
    induction y using ExteriorAlgebra.induction with
    | algebraMap b =>
      have h1 : (1 : P) ⊗ₜ[B] algebraMap B (DeRhamAlg K B) b =
          algebraMap P (P ⊗[B] DeRhamAlg K B) (algebraMap B P b) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inr P _ _)
            (ExteriorAlgebra.baseChangeEquiv B _ P ((1 : P) ⊗ₜ[B] algebraMap B (DeRhamAlg K B) b))) = _
      rw [h1, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι η =>
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inr P _ _)
            (ExteriorAlgebra.baseChangeEquiv B _ P ((1 : P) ⊗ₜ[B] ExteriorAlgebra.ι B η))) = _
      rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι, exteriorAlgebraEquiv_ι,
          LinearMap.inr_apply, kaehlerPushoutEquiv_inr, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨b, rfl⟩; rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro b u _ hu; rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul P b]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hmul : deRhamAlgPushoutEquiv K A B P (x ⊗ₜ[K] y) = eLeft x * eRight y := by
    have hsymm : ∀ (a : ExteriorAlgebra P (P ⊗[A] KaehlerDifferential K A))
        (b : ExteriorAlgebra P (P ⊗[B] KaehlerDifferential K B)),
        (ExteriorAlgebra.prodEquivTensor P (P ⊗[A] KaehlerDifferential K A)
            (P ⊗[B] KaehlerDifferential K B)).symm
          (GradedTensorProduct.of P (fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
            (fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B)) (a ⊗ₜ[P] b)) =
        ExteriorAlgebra.map (LinearMap.inl P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)) a *
          ExteriorAlgebra.map (LinearMap.inr P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)) b :=
      fun a b => GradedTensorProduct.lift_tmul (R := P)
        (𝒜 := fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
        (ℬ := fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B))
        (f := ExteriorAlgebra.map (LinearMap.inl P
          (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))
        (g := ExteriorAlgebra.map (LinearMap.inr P
          (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))
        (h_anti_commutes := ExteriorAlgebra.map_inl_inr_anticomm P) (a := a) (b := b)
    have heL : eLeft x = exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
        (ExteriorAlgebra.map (LinearMap.inl P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B))
          (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P (1 ⊗ₜ[A] x))) := rfl
    have heR : eRight y = exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
        (ExteriorAlgebra.map (LinearMap.inr P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B))
          (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P (1 ⊗ₜ[B] y))) := rfl
    simp only [deRhamAlgPushoutEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      pushoutTensorEquiv_symm_tmul, TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv]
    rw [hsymm, map_mul, heL, heR]
  rw [hmul, hL, hR]

end PushoutDeRham

theorem deRhamTensorMap_bijective {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (n : ℕ) :
    Function.Bijective (deRhamTensorMapFun K f g n) := by
  let _ : Algebra A P := f.toRingHom.toAlgebra
  let _ : Algebra B P := g.toRingHom.toAlgebra
  have _ : IsScalarTower K A P := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  have _ : IsScalarTower K B P := IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
  let eP : A ⊗[K] B ≃ₐ[K] P := AlgEquiv.ofBijective _ hbij
  have _ : Algebra.IsPushout K A B P :=
    ⟨IsBaseChange.of_equiv
      { __ := eP.toAddEquiv
        map_smul' := fun a t => by
          induction t using TensorProduct.inductionOn with
          | tmul a' b =>
            change f (a * a') * g b = f a * (f a' * g b)
            rw [map_mul, mul_assoc]
          | add x y hx hy =>
            change eP (a • (x + y)) = a • eP (x + y)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hx hy }
      (fun b => by change f 1 * g b = g b; rw [map_one, one_mul])⟩
  -- Check `IsScalarTower.toAlgHom K A P = f` and `IsScalarTower.toAlgHom K B P = g`:
  have hf_eq : IsScalarTower.toAlgHom K A P = f := AlgHom.ext fun _ => rfl
  have hg_eq : IsScalarTower.toAlgHom K B P = g := AlgHom.ext fun _ => rfl
  let eAlg : DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P :=
    deRhamAlgPushoutEquiv K A B P
  have heAlg_tmul : ∀ (x : DeRhamAlg K A) (y : DeRhamAlg K B),
      eAlg (x ⊗ₜ[K] y) = deRhamAlgMap f x * deRhamAlgMap g y := fun x y => by
    rw [← hf_eq, ← hg_eq]; exact deRhamAlgPushoutEquiv_tmul K A B P x y
  -- Typed projection map `DeRhamAlg A ⊗ DeRhamAlg B →ₗ[K] Tot^n`:
  let projTot : DeRhamAlg K A ⊗[K] DeRhamAlg K B →ₗ[K]
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n :=
    { toFun := fun t p q _ =>
        TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
          ((deRhamModuleProj K B q).restrictScalars K) t
      map_add' := fun t₁ t₂ => by funext p q _; exact map_add _ t₁ t₂
      map_smul' := fun r t => by funext p q _; exact map_smul _ r t }
  let invFun : deRhamModule K P n →
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n :=
    fun ω => projTot (eAlg.symm ω.1)
  have hcoe_fwd : ∀ z : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n,
      (deRhamTensorMapFun K f g n z).1 =
        eAlg (∑ p : Fin (n + 1),
          TensorProduct.map ((⋀[A]^p.1 (KaehlerDifferential K A)).subtype.restrictScalars K)
            ((⋀[B]^(n - p.1) (KaehlerDifferential K B)).subtype.restrictScalars K)
            (z p.1 (n - p.1) ⟨by omega⟩)) := by
    intro z
    rw [map_sum eAlg]
    change (⋀[P]^n (KaehlerDifferential K P)).subtype (∑ p : Fin (n + 1), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨v, hv⟩ : ∃ v : deRhamModule K A p.1 ⊗[K] deRhamModule K B (n - p.1),
        v = z p.1 (n - p.1) ⟨by omega⟩ := ⟨_, rfl⟩
    rw [← hv]
    clear hv
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      change deRhamAlgMap f α.1 * deRhamAlgMap g β.1 = eAlg (α.1 ⊗ₜ[K] β.1)
      exact (heAlg_tmul α.1 β.1).symm
    | add v₁ v₂ h1 h2 =>
      rw [map_add, map_add, map_add, map_add, h1, h2]
  have hproj_same : ∀ (p q : ℕ) (v : deRhamModule K A p ⊗[K] deRhamModule K B q),
      TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
        ((deRhamModuleProj K B q).restrictScalars K)
        (TensorProduct.map ((⋀[A]^p (KaehlerDifferential K A)).subtype.restrictScalars K)
          ((⋀[B]^q (KaehlerDifferential K B)).subtype.restrictScalars K) v) = v := by
    intro p q v
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      change deRhamModuleProj K A p α.1 ⊗ₜ[K] deRhamModuleProj K B q β.1 = α ⊗ₜ[K] β
      rw [deRhamModuleProj_coe, deRhamModuleProj_coe]
    | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
  have hproj_ne : ∀ (p p' q q' : ℕ) (_hne : p ≠ p') (v : deRhamModule K A p ⊗[K] deRhamModule K B q),
      TensorProduct.map ((deRhamModuleProj K A p').restrictScalars K)
        ((deRhamModuleProj K B q').restrictScalars K)
        (TensorProduct.map ((⋀[A]^p (KaehlerDifferential K A)).subtype.restrictScalars K)
          ((⋀[B]^q (KaehlerDifferential K B)).subtype.restrictScalars K) v) = 0 := by
    intro p p' q q' hne v
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      change deRhamModuleProj K A p' α.1 ⊗ₜ[K] deRhamModuleProj K B q' β.1 = 0
      rw [deRhamModuleProj_of_ne K p' p hne α, TensorProduct.zero_tmul]
    | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
  refine ⟨Function.LeftInverse.injective (g := invFun) fun z => ?_,
          Function.RightInverse.surjective (g := invFun) fun ω => ?_⟩
  · funext p' q' h
    change TensorProduct.map ((deRhamModuleProj K A p').restrictScalars K)
      ((deRhamModuleProj K B q').restrictScalars K) (eAlg.symm (deRhamTensorMapFun K f g n z).1) = _
    rw [hcoe_fwd z, LinearEquiv.symm_apply_apply, map_sum]
    have hp'_lt : p' < n + 1 := by have := h.down; omega
    rw [Finset.sum_eq_single ⟨p', hp'_lt⟩]
    · have hq'_eq : n - p' = q' := by have := h.down; omega
      subst hq'_eq
      exact hproj_same p' (n - p') (z p' (n - p') h)
    · intro p _ hpne
      have hne : p.1 ≠ p' := fun e => hpne (Fin.ext e)
      exact hproj_ne p.1 p' (n - p.1) q' hne (z p.1 (n - p.1) ⟨by omega⟩)
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · have hproj : ∀ t : DeRhamAlg K A ⊗[K] DeRhamAlg K B,
        deRhamModuleProj K P n (eAlg t) = deRhamTensorMapFun K f g n (projTot t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h1 h2 =>
        rw [map_add eAlg, map_add (deRhamModuleProj K P n), map_add projTot,
            map_add (deRhamTensorMapFun K f g n), h1, h2]
      | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn (fun i => ⋀[A]^i (KaehlerDifferential K A)) with
        | zero =>
          rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [TensorProduct.add_tmul, map_add eAlg, map_add (deRhamModuleProj K P n),
              map_add projTot, map_add (deRhamTensorMapFun K f g n), hx₁, hx₂]
        | @homogeneous i α =>
          induction y using DirectSum.Decomposition.inductionOn (fun j => ⋀[B]^j (KaehlerDifferential K B)) with
          | zero =>
            rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [TensorProduct.tmul_add, map_add eAlg, map_add (deRhamModuleProj K P n),
                map_add projTot, map_add (deRhamTensorMapFun K f g n), hy₁, hy₂]
          | @homogeneous j β =>
            have hmem : eAlg (α.1 ⊗ₜ[K] β.1) ∈ ⋀[P]^(i + j) (KaehlerDifferential K P) := by
              rw [heAlg_tmul]
              exact SetLike.GradedMul.mul_mem (deRhamAlgMap_mem_exteriorPower f α.2)
                (deRhamAlgMap_mem_exteriorPower g β.2)
            by_cases hij : i + j = n
            · subst hij
              have hLHS : deRhamModuleProj K P (i + j) (eAlg (α.1 ⊗ₜ[K] β.1)) =
                  ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩ :=
                deRhamModuleProj_coe K P (i + j) ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩
              rw [hLHS]
              change _ = ∑ p : Fin (i + j + 1), _
              rw [Finset.sum_eq_single ⟨i, by omega⟩]
              · apply Subtype.ext
                have hprojβ : ∀ q' : ℕ, q' = j →
                    ((deRhamModuleProj K B q' β.1 : deRhamModule K B q') : DeRhamAlg K B) = β.1 := by
                  rintro q' rfl; rw [deRhamModuleProj_coe]
                change eAlg (α.1 ⊗ₜ[K] β.1) =
                  (deRhamCast K (show i + (i + j - i) = i + j by omega)
                    (deRhamWedge K P i (i + j - i) (deRhamMap f i (deRhamModuleProj K A i α.1))
                      (deRhamMap g (i + j - i) (deRhamModuleProj K B (i + j - i) β.1)))).1
                rw [deRhamCast_coe, deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe,
                  deRhamModuleProj_coe K A i α, hprojβ (i + j - i) (by omega), heAlg_tmul]
              · intro p _ hpne
                have hne : i ≠ p.1 := fun e => hpne (Fin.ext e.symm)
                change TensorProduct.lift _ (TensorProduct.map ((deRhamModuleProj K A p.1).restrictScalars K)
                  ((deRhamModuleProj K B (i + j - p.1)).restrictScalars K) (α.1 ⊗ₜ[K] β.1)) = 0
                rw [TensorProduct.map_tmul]
                change TensorProduct.lift _ ((deRhamModuleProj K A p.1 α.1) ⊗ₜ[K] _) = 0
                rw [deRhamModuleProj_of_ne K p.1 i hne α, TensorProduct.zero_tmul, map_zero]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            · have hLHS : deRhamModuleProj K P n (eAlg (α.1 ⊗ₜ[K] β.1)) = 0 :=
                deRhamModuleProj_of_ne K n (i + j) hij ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩
              rw [hLHS]
              symm
              change ∑ p : Fin (n + 1), _ = 0
              refine Finset.sum_eq_zero fun p _ => ?_
              change TensorProduct.lift _ (TensorProduct.map ((deRhamModuleProj K A p.1).restrictScalars K)
                ((deRhamModuleProj K B (n - p.1)).restrictScalars K) (α.1 ⊗ₜ[K] β.1)) = 0
              rw [TensorProduct.map_tmul]
              change TensorProduct.lift _ ((deRhamModuleProj K A p.1 α.1) ⊗ₜ[K] (deRhamModuleProj K B (n - p.1) β.1)) = 0
              by_cases hpi : i = p.1
              · have hqj : j ≠ n - p.1 := by omega
                rw [deRhamModuleProj_of_ne K (n - p.1) j hqj β, TensorProduct.tmul_zero, map_zero]
              · rw [deRhamModuleProj_of_ne K p.1 i hpi α, TensorProduct.zero_tmul, map_zero]
    have hres := hproj (eAlg.symm ω.1)
    rw [LinearEquiv.apply_symm_apply, deRhamModuleProj_coe] at hres
    exact hres.symm

theorem deRhamTensorMap_isQuasiIso {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _))) :
    (deRhamTensorMap K f g).IsQuasiIso := by
  have hdeg : ∀ k : ℤ, Function.Bijective ((deRhamTensorMap K f g).f k) := fun k => by
    cases k with
    | ofNat m => exact deRhamTensorMap_bijective K f g hbij m
    | negSucc j =>
      have h1 : Subsingleton ((tensorComplex (deRhamComplex K A) (deRhamComplex K B)).obj (Int.negSucc j)) :=
        inferInstanceAs (Subsingleton PUnit)
      have h2 : Subsingleton ((deRhamComplex K P).obj (Int.negSucc j)) :=
        inferInstanceAs (Subsingleton PUnit)
      exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
             fun _ => ⟨PUnit.unit, @Subsingleton.elim _ h2 _ _⟩⟩
  let inv : KChainMap (deRhamComplex K P) (tensorComplex (deRhamComplex K A) (deRhamComplex K B)) :=
    { f := fun k => (LinearEquiv.ofBijective _ (hdeg k)).symm.toLinearMap
      comm := fun k => LinearMap.ext fun y => by
        apply (hdeg (k + 1)).1
        have h1 := (deRhamTensorMap K f g).comm_apply k ((LinearEquiv.ofBijective _ (hdeg k)).symm y)
        have h2 : (deRhamTensorMap K f g).f k ((LinearEquiv.ofBijective _ (hdeg k)).symm y) = y :=
          (LinearEquiv.ofBijective _ (hdeg k)).apply_symm_apply y
        have h3 : (deRhamTensorMap K f g).f (k + 1)
            ((LinearEquiv.ofBijective _ (hdeg (k + 1))).symm ((deRhamComplex K P).d k y)) =
            (deRhamComplex K P).d k y :=
          (LinearEquiv.ofBijective _ (hdeg (k + 1))).apply_symm_apply _
        change (deRhamTensorMap K f g).f (k + 1)
            ((tensorComplex (deRhamComplex K A) (deRhamComplex K B)).d k
              ((LinearEquiv.ofBijective _ (hdeg k)).symm y)) =
          (deRhamTensorMap K f g).f (k + 1)
            ((LinearEquiv.ofBijective _ (hdeg (k + 1))).symm ((deRhamComplex K P).d k y))
        rw [← h1, h2, h3] }
  have hL : inv.comp (deRhamTensorMap K f g) = KChainMap.id _ := by
    apply KChainMap.ext; intro k; refine LinearMap.ext fun x => ?_
    exact (LinearEquiv.ofBijective _ (hdeg k)).symm_apply_apply x
  have hR : (deRhamTensorMap K f g).comp inv = KChainMap.id _ := by
    apply KChainMap.ext; intro k; refine LinearMap.ext fun y => ?_
    exact (LinearEquiv.ofBijective _ (hdeg k)).apply_symm_apply y
  intro n
  exact ⟨Function.LeftInverse.injective (g := inv.mapH n) fun x => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp inv (deRhamTensorMap K f g) n).symm x
      rw [hL, KChainMap.mapH_id] at this; exact this,
    Function.RightInverse.surjective (g := inv.mapH n) fun y => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp (deRhamTensorMap K f g) inv n).symm y
      rw [hR, KChainMap.mapH_id] at this; exact this⟩

end AffineDeRhamKunnethProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethAlgebraAffineBundle.{u} where
  deRhamTensorMap_bijective := @HodgeComputer.CechDeRham.deRhamTensorMap_bijective.{u}
  deRhamTensorMap_isQuasiIso := @HodgeComputer.CechDeRham.deRhamTensorMap_isQuasiIso.{u}
