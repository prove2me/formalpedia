-- Prove2me | solution 1 for BipartiteQS.Semigroup.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:04:37.703428+00:00
-- url     : https://prove2.me/submissions/4bf54c27-e359-42e5-9e69-eea264fed861

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

open BipartiteQS.Semigroup

open scoped TensorProduct

namespace P2M_5fa18917

open Representation

/-- Equivalent representations have invariant subspaces of equal dimension. -/
theorem finrank_invariants_eq {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ₁ : Representation ℂ G V} {ρ₂ : Representation ℂ G W}
    (φ : ρ₁.Equiv ρ₂) :
    Module.finrank ℂ ρ₁.invariants = Module.finrank ℂ ρ₂.invariants := by
  set e : V ≃ₗ[ℂ] W := φ.toLinearEquiv with he
  have hφ : ∀ g v, e (ρ₁ g v) = ρ₂ g (e v) := fun g v =>
    IntertwiningMap.isIntertwining ρ₁ ρ₂ φ.toIntertwiningMap g v
  have h : ρ₁.invariants.map (e : V →ₗ[ℂ] W) = ρ₂.invariants := by
    ext w
    simp only [Submodule.mem_map, Representation.mem_invariants, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩ g
      rw [← hφ, hv g]
    · intro hw
      refine ⟨e.symm w, fun g => ?_, e.apply_symm_apply w⟩
      apply e.injective
      rw [hφ, e.apply_symm_apply, hw g]
  rw [← h, LinearEquiv.finrank_map_eq]

theorem finrank_intertwining_eq {G : Type} [Group G] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G U)
    {A : Type} (W : A → Type) [∀ α, AddCommGroup (W α)] [∀ α, Module ℂ (W α)]
    [∀ α, FiniteDimensional ℂ (W α)] (σ : ∀ α, Representation ℂ G (W α))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β : A, α ≠ β → IsEmpty ((σ α).Equiv (σ β)))
    (m : A → ℕ) (hdec : IsDecomposition ρ W σ m) (α : A) :
    Module.finrank ℂ (IntertwiningMap ρ (σ α)) = m α := by
  classical
  obtain ⟨Φ, hΦ⟩ := hdec
  -- every irreducible representation space is nontrivial
  have hnt : ∀ β, Nontrivial (W β) := fun β => by
    have := (irreducible_iff_isSimpleModule_asModule (σ β)).mp (hirr β)
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (σ β).asModule
  -- the inclusions of the summands
  let incl : ∀ β, Fin (m β) → W β →ₗ[ℂ] U := fun β j =>
    (Φ.symm : (∀ β, Fin (m β) → W β) →ₗ[ℂ] U) ∘ₗ
      LinearMap.single ℂ (fun β => Fin (m β) → W β) β ∘ₗ
        LinearMap.single ℂ (fun _ : Fin (m β) => W β) j
  have hincl : ∀ β j w, Φ (incl β j w) = Pi.single β (Pi.single j w) := by
    intro β j w
    simp [incl]
  have hincl_int : ∀ β j (g : G) (w : W β), incl β j (σ β g w) = ρ g (incl β j w) := by
    intro β j g w
    apply Φ.injective
    rw [hincl]
    funext γ k
    rw [hΦ, hincl]
    by_cases hγ : γ = β
    · subst hγ
      by_cases hk : k = j
      · subst hk
        simp
      · simp [Pi.single_eq_of_ne hk]
    · simp [Pi.single_eq_of_ne hγ]
  let ι : ∀ β, Fin (m β) → IntertwiningMap (σ β) ρ := fun β j =>
    (incl β j).intertwiningMap_of_isIntertwiningMap (σ β) ρ (fun g w => hincl_int β j g w)
  have hι : ∀ β j w, ι β j w = incl β j w := fun _ _ _ => rfl
  -- the projections onto the summands of type `α`
  let proj : Fin (m α) → U →ₗ[ℂ] W α := fun j =>
    LinearMap.proj j ∘ₗ LinearMap.proj α ∘ₗ (Φ : U →ₗ[ℂ] (∀ β, Fin (m β) → W β))
  have hproj : ∀ j u, proj j u = Φ u α j := fun _ _ => rfl
  let π : Fin (m α) → IntertwiningMap ρ (σ α) := fun j =>
    (proj j).intertwiningMap_of_isIntertwiningMap ρ (σ α) (fun g u => by rw [hproj, hproj, hΦ])
  have hπ : ∀ j u, π j u = Φ u α j := fun _ _ => rfl
  -- only finitely many multiplicities are nonzero
  have hfin : Set.Finite {β | m β ≠ 0} := by
    have hw : ∀ β, ∃ w : W β, w ≠ 0 := fun β => by
      have := hnt β
      exact exists_ne 0
    choose w hw using hw
    have hli' : LinearIndependent ℂ (fun β : {β // m β ≠ 0} =>
        (Pi.single β.1 (fun _ => w β.1) : ∀ β, Fin (m β) → W β)) := by
      rw [linearIndependent_iff']
      intro s g hs i hi
      have hj0 : 0 < m i.1 := Nat.pos_of_ne_zero i.2
      have h1 := congr_fun (congr_fun hs i.1) ⟨0, hj0⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · simp only [Pi.single_eq_same] at h1
        exact (smul_eq_zero.mp h1).resolve_right (hw i.1)
      · intro b _ hb
        have hb' : i.1 ≠ b.1 := fun h => hb (Subtype.ext h).symm
        simp [Pi.single_eq_of_ne hb']
      · intro h
        exact absurd hi h
    have hli := hli'.map' (Φ.symm : (∀ β, Fin (m β) → W β) →ₗ[ℂ] U) (LinearEquiv.ker _)
    have := hli.finite_of_isNoetherian
    exact Set.finite_coe_iff.mp this
  set T := hfin.toFinset with hTdef
  have hT : ∀ β, m β ≠ 0 → β ∈ T := fun β h => hfin.mem_toFinset.mpr h
  -- every vector is the sum of its components
  have hexp : ∀ u, u = ∑ β ∈ T, ∑ j : Fin (m β), incl β j (Φ u β j) := by
    intro u
    apply Φ.injective
    simp only [map_sum, hincl]
    funext γ k
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single γ]
    · simp only [Pi.single_eq_same]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro h
      exact absurd (hT γ (Nat.pos_iff_ne_zero.mp k.pos)) h
  have := hirr α
  -- restriction to the summands of type `α`
  let Ψ : IntertwiningMap ρ (σ α) →ₗ[ℂ] (Fin (m α) → IntertwiningMap (σ α) (σ α)) :=
    { toFun := fun f j => f.comp (ι α j)
      map_add' := fun f g => by
        funext j
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        rfl
      map_smul' := fun c f => by
        funext j
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        rfl }
  have hΨ : ∀ f j, Ψ f j = f.comp (ι α j) := fun _ _ => rfl
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hterm : ∀ β (j : Fin (m β)) (x : W β), f (incl β j x) = 0 := by
      intro β j x
      rw [← hι, ← IntertwiningMap.comp_apply]
      by_cases hβ : β = α
      · subst hβ
        have h0 : f.comp (ι β j) = 0 := by
          rw [← hΨ, hf]
          rfl
        rw [h0]
        rfl
      · have := hirr β
        have := hineq β α hβ
        rw [Subsingleton.elim (f.comp (ι β j)) 0]
        rfl
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply]
    rw [hexp u, map_sum]
    simp only [map_sum, hterm, Finset.sum_const_zero]
  have hΨsurj : Function.Surjective Ψ := by
    intro F
    refine ⟨∑ j, (F j).comp (π j), ?_⟩
    funext j'
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply, hΨ,
      IntertwiningMap.comp_apply, IntertwiningMap.sum_apply]
    have hπι : ∀ j, π j (ι α j' w) = (Pi.single j' w : Fin (m α) → W α) j := by
      intro j
      rw [hπ, hι, hincl]
      simp
    simp only [IntertwiningMap.comp_apply, hπι]
    rw [Finset.sum_eq_single j']
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e := LinearEquiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [IsIrreducible.finrank_intertwiningMap_self]

end P2M_5fa18917

open P2M_5fa18917 in
theorem solution {G : Type} [Group G] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G U)
    {A : Type} (W : A → Type) [∀ α, AddCommGroup (W α)] [∀ α, Module ℂ (W α)]
    [∀ α, FiniteDimensional ℂ (W α)] (σ : ∀ α, Representation ℂ G (W α))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β : A, α ≠ β → IsEmpty ((σ α).Equiv (σ β)))
    (m : A → ℕ) (hdec : IsDecomposition ρ W σ m) (α : A) :
    m α = Module.finrank ℂ (ρ.dual.tprod (σ α)).invariants ∧
      m α = Module.finrank ℂ (homG ρ (σ α)) := by
  have h1 : Module.finrank ℂ (homG ρ (σ α)) = m α := by
    unfold homG
    rw [LinearEquiv.finrank_eq (Representation.invariantsEquivIntertwiningMap ρ (σ α))]
    exact finrank_intertwining_eq ρ W σ hirr hineq m hdec α
  have h2 : Module.finrank ℂ (ρ.dual.tprod (σ α)).invariants
      = Module.finrank ℂ (homG ρ (σ α)) :=
    finrank_invariants_eq (Representation.Equiv.dualTensorHom ρ (σ α))
  exact ⟨(h2.trans h1).symm, h1.symm⟩
