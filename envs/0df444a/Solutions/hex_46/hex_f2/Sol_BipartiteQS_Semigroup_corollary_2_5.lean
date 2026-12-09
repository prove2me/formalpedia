-- Prove2me | solution 1 for BipartiteQS.Semigroup.corollary_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:06:58.298657+00:00
-- url     : https://prove2.me/submissions/20c5d3a7-cc58-44dc-b3ea-e27a3fdbfe76

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false
open scoped TensorProduct

/-- `dualTensorHom` intertwines `V⋆ ⊗ W` with `hom(V, W)`. -/
theorem bq_equivariant {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G)
    (x : Module.Dual ℂ V ⊗[ℂ] W) :
    dualTensorHom ℂ V W ((ρ.dual.tprod σ) g x) =
      Representation.linHom ρ σ g (dualTensorHom ℂ V W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    ext v
    simp [Representation.tprod_apply, Representation.dual_apply, Representation.linHom_apply,
      dualTensorHom_apply]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `dualTensorHom` inverts `homToTensor b`. -/
theorem bq_dth_homToTensor {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (A : V →ₗ[ℂ] W) : dualTensorHom ℂ V W (BipartiteQS.Semigroup.homToTensor b A) = A := by
  ext v
  simp [BipartiteQS.Semigroup.homToTensor]
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul]

theorem bq_e_apply {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (A : V →ₗ[ℂ] W) :
    (dualTensorHomEquivOfBasis (N := W) b).symm A = BipartiteQS.Semigroup.homToTensor b A := by
  rw [LinearEquiv.symm_apply_eq, dualTensorHomEquivOfBasis_apply, bq_dth_homToTensor]

theorem bq_21 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (Module.Dual ℂ V ⊗[ℂ] W),
      ∀ A : V →ₗ[ℂ] W, e A = BipartiteQS.Semigroup.homToTensor b A := by
  classical
  exact ⟨(dualTensorHomEquivOfBasis (N := W) b).symm, bq_e_apply b⟩

/-- `x` is invariant in `V⋆ ⊗ W` iff `dualTensorHom x ∈ hom_G(V, W)`. -/
theorem bq_mem_inv_iff {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (x : Module.Dual ℂ V ⊗[ℂ] W) :
    x ∈ (ρ.dual.tprod σ).invariants ↔
      dualTensorHom ℂ V W x ∈ BipartiteQS.Semigroup.homG ρ σ := by
  classical
  have hinj : Function.Injective (dualTensorHom ℂ V W) :=
    (dualTensorHomEquivOfBasis (N := W) (Module.finBasis ℂ V)).injective
  simp only [BipartiteQS.Semigroup.homG, Representation.mem_invariants]
  constructor
  · intro h g
    rw [← bq_equivariant, h g]
  · intro h g
    apply hinj
    rw [bq_equivariant, h g]

theorem bq_25 {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ e : BipartiteQS.Semigroup.homG ρ σ ≃ₗ[ℂ] (ρ.dual.tprod σ).invariants,
      ∀ A : BipartiteQS.Semigroup.homG ρ σ,
        (e A : Module.Dual ℂ V ⊗[ℂ] W) = BipartiteQS.Semigroup.homToTensor b (A : V →ₗ[ℂ] W) := by
  classical
  set E := (dualTensorHomEquivOfBasis (N := W) b).symm with hE
  have hmap : (BipartiteQS.Semigroup.homG ρ σ).map (E : (V →ₗ[ℂ] W) →ₗ[ℂ] _) =
      (ρ.dual.tprod σ).invariants := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    rw [Submodule.mem_comap, bq_mem_inv_iff, hE, LinearEquiv.symm_symm]
    rfl
  exact ⟨E.ofSubmodules _ _ hmap, fun A => by
    exact bq_e_apply b (A : V →ₗ[ℂ] W)⟩

theorem bq_24 {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    (∀ g : G, (ρ.dual.tprod ρ) g (BipartiteQS.Semigroup.canonicalVec b) =
        BipartiteQS.Semigroup.canonicalVec b) ∧
      (ρ.IsIrreducible →
        ∀ x ∈ (ρ.dual.tprod ρ).invariants,
          ∃ c : ℂ, x = c • BipartiteQS.Semigroup.canonicalVec b) := by
  classical
  have hinj : Function.Injective (dualTensorHom ℂ V V) :=
    (dualTensorHomEquivOfBasis (N := V) b).injective
  have hcan : dualTensorHom ℂ V V (BipartiteQS.Semigroup.canonicalVec b) = LinearMap.id :=
    bq_dth_homToTensor b LinearMap.id
  refine ⟨fun g => hinj ?_, fun hirr x hx => ?_⟩
  · rw [bq_equivariant, hcan, Representation.linHom_apply]
    ext v
    simp [← Module.End.mul_apply, ← map_mul]
  · have := hirr
    set A := dualTensorHom ℂ V V x with hA
    have hAG : ∀ g, Representation.linHom ρ ρ g A = A := by
      intro g
      rw [hA, ← bq_equivariant, (Representation.mem_invariants _ x).mp hx g]
    have hcomm : ∀ (g : G) (v : V), A (ρ g v) = ρ g (A v) := by
      intro g v
      have := congrArg (fun F : V →ₗ[ℂ] V => F (ρ g v)) (hAG g)
      simp only [Representation.linHom_apply, LinearMap.comp_apply] at this
      rw [← this]
      simp [← Module.End.mul_apply, ← map_mul]
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 (LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ A hcomm)
    refine ⟨c, hinj ?_⟩
    rw [map_smul, hcan, ← hA]
    ext v
    have := congrArg (fun F : Representation.IntertwiningMap ρ ρ => F v) hc
    simpa using this.symm

open BipartiteQS.Semigroup in
theorem solution {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ e : homG ρ σ ≃ₗ[ℂ] (ρ.dual.tprod σ).invariants,
      ∀ A : homG ρ σ, (e A : Module.Dual ℂ V ⊗[ℂ] W) = homToTensor b (A : V →ₗ[ℂ] W) :=
  bq_25 ρ σ b
