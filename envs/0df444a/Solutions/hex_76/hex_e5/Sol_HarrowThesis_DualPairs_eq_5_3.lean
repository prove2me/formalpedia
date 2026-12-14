-- Prove2me | solution 1 for HarrowThesis.DualPairs.eq_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:56:31.009412+00:00
-- url     : https://prove2.me/submissions/5b82d296-fb8f-40f6-8fe7-0281f89ae776

import Mathlib
import Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics

open scoped TensorProduct

open HarrowThesis.DualPairs

namespace P2M_76e5e273

open Module

variable {G : Type*} [Group G]

lemma mem_homInv_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (f : V₁ →ₗ[ℂ] V₂) :
    f ∈ homInv ρ₁ ρ₂ ↔ ∀ g a, f (ρ₁ g a) = ρ₂ g (f a) := by
  rw [homInv, Representation.mem_invariants]
  constructor
  · intro h g a
    have := congrArg (fun F => F (ρ₁ g a)) (h g)
    simp only [Representation.linHom_apply, LinearMap.comp_apply] at this
    rw [← this, Representation.inv_self_apply]
  · intro h g
    ext a
    simp only [Representation.linHom_apply, LinearMap.comp_apply]
    rw [h, Representation.self_inv_apply]

lemma inner_unitary_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {R : Representation ℂ G V} (hR : IsUnitaryRep R) (g : G) (u v : V) :
    inner ℂ (R g⁻¹ u) v = inner ℂ u (R g v) := by
  rw [← hR g (R g⁻¹ u) v, Representation.self_inv_apply]

lemma adjoint_intertwine {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {R : Representation ℂ G V} {ρ : Representation ℂ G W} (hR : IsUnitaryRep R)
    (hρ : IsUnitaryRep ρ) (h : W →ₗ[ℂ] V) (hh : ∀ g a, h (ρ g a) = R g (h a)) (g : G) (v : V) :
    LinearMap.adjoint h (R g v) = ρ g (LinearMap.adjoint h v) := by
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.adjoint_inner_right, ← inner_unitary_inv hR, ← hh,
    ← LinearMap.adjoint_inner_right, inner_unitary_inv hρ]

lemma schur_zero {ι : Type*} (U : ι → Type) [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace ℂ (U i)] (r : ∀ i, Representation ℂ G (U i))
    (hr : IsCompleteIrrepFamily U r) {i j : ι} (hij : i ≠ j) (T : U i →ₗ[ℂ] U j)
    (hT : ∀ g a, T (r i g a) = r j g (T a)) : T = 0 := by
  by_contra hT0
  have hker : LinearMap.ker T = ⊥ := by
    rcases (hr.1 i).2.2 (LinearMap.ker T) (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hT, hv, map_zero]) with h | h
    · exact h
    · exfalso; apply hT0; ext a
      have : a ∈ LinearMap.ker T := h ▸ Submodule.mem_top
      simpa using this
  have hrange : LinearMap.range T = ⊤ := by
    rcases (hr.1 j).2.2 (LinearMap.range T) (fun g v hv => by
        obtain ⟨a, rfl⟩ := hv
        exact ⟨r i g a, hT g a⟩) with h | h
    · exfalso; apply hT0; ext a
      have : T a ∈ LinearMap.range T := ⟨a, rfl⟩
      rw [h, Submodule.mem_bot] at this
      simpa using this
    · exact h
  have hbij : Function.Bijective T :=
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  apply hij
  apply hr.2.1 i j
  refine ⟨LinearEquiv.ofBijective T hbij, fun g => ?_⟩
  ext a
  simp [hT]

lemma schur_scalar {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) (hρ : IsIrreducibleFamily (X := G) ⇑ρ)
    (T : W →ₗ[ℂ] W) (hT : ∀ g a, T (ρ g a) = ρ g (T a)) : ∃ c : ℂ, ∀ a, T a = c • a := by
  have := hρ.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hinv : ∀ g, ∀ w ∈ LinearMap.ker (T - c • LinearMap.id),
      ρ g w ∈ LinearMap.ker (T - c • LinearMap.id) := by
    intro g w hw
    rw [LinearMap.mem_ker] at hw ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hw ⊢
    rw [hT, ← map_smul, ← map_sub, hw, map_zero]
  rcases hρ.2 _ hinv with h | h
  · exfalso
    have hvk : v ∈ LinearMap.ker (T - c • LinearMap.id) := by
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [hv.apply_eq_smul, sub_self]
    rw [h, Submodule.mem_bot] at hvk
    exact hv.2 hvk
  · intro a
    have : a ∈ LinearMap.ker (T - c • LinearMap.id) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
    exact sub_eq_zero.mp this

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [DecidableEq ι] (U : ι → Type) [∀ i, NormedAddCommGroup (U i)]
  [∀ i, InnerProductSpace ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]

lemma isotypicMap_lof (R : Representation ℂ G V) (r : ∀ i, Representation ℂ G (U i))
    (i : ι) (a : U i) (f : homInv (r i) R) :
    isotypicMap R U r (DirectSum.lof ℂ ι (fun i => U i ⊗[ℂ] homInv (r i) R) i (a ⊗ₜ f)) =
      (f : U i →ₗ[ℂ] V) a := by
  simp [isotypicMap, DirectSum.toModule_lof]

lemma isotypicMap_of (R : Representation ℂ G V) (r : ∀ i, Representation ℂ G (U i))
    (i : ι) (a : U i) (f : homInv (r i) R) :
    isotypicMap R U r (DirectSum.of (fun i => U i ⊗[ℂ] homInv (r i) R) i (a ⊗ₜ f)) =
      (f : U i →ₗ[ℂ] V) a := by
  rw [← DirectSum.lof_eq_of ℂ]
  exact isotypicMap_lof U R r i a f

lemma adj_comp_same (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r)
    (j : ι) (u₀ : U j) (hu₀ : inner ℂ u₀ u₀ = (1 : ℂ)) (h f : homInv (r j) R) (a : U j) :
    LinearMap.adjoint (h : U j →ₗ[ℂ] V) ((f : U j →ₗ[ℂ] V) a) =
      inner ℂ ((h : U j →ₗ[ℂ] V) u₀) ((f : U j →ₗ[ℂ] V) u₀) • a := by
  obtain ⟨c, hc⟩ := schur_scalar (r j) (hr.1 j).2
    (LinearMap.adjoint (h : U j →ₗ[ℂ] V) ∘ₗ (f : U j →ₗ[ℂ] V)) (by
      intro g a
      simp only [LinearMap.comp_apply]
      rw [(mem_homInv_iff _ _ _).mp f.2 g a,
        adjoint_intertwine hR (hr.1 j).1 _ ((mem_homInv_iff _ _ _).mp h.2)])
  have h1 : ∀ x, LinearMap.adjoint (h : U j →ₗ[ℂ] V) ((f : U j →ₗ[ℂ] V) x) = c • x := hc
  rw [h1, ← LinearMap.adjoint_inner_right, h1, inner_smul_right, hu₀, mul_one]

lemma adj_comp_ne (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r)
    {i j : ι} (hij : i ≠ j) (h : homInv (r j) R) (f : homInv (r i) R) (a : U i) :
    LinearMap.adjoint (h : U j →ₗ[ℂ] V) ((f : U i →ₗ[ℂ] V) a) = 0 := by
  have := schur_zero U r hr hij (LinearMap.adjoint (h : U j →ₗ[ℂ] V) ∘ₗ (f : U i →ₗ[ℂ] V)) (by
    intro g a
    simp only [LinearMap.comp_apply]
    rw [(mem_homInv_iff _ _ _).mp f.2 g a,
      adjoint_intertwine hR (hr.1 j).1 _ ((mem_homInv_iff _ _ _).mp h.2)])
  simpa using congrArg (fun L => L a) this

lemma exists_left_inverse (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r) (j : ι) :
    ∃ Θ : V →ₗ[ℂ] (U j ⊗[ℂ] homInv (r j) R),
      (∀ (a : U j) (f : homInv (r j) R), Θ ((f : U j →ₗ[ℂ] V) a) = a ⊗ₜ f) ∧
      (∀ i, i ≠ j → ∀ (a : U i) (f : homInv (r i) R), Θ ((f : U i →ₗ[ℂ] V) a) = 0) := by
  -- a unit vector of `U j`
  have := (hr.1 j).2.1
  have hpos : 0 < finrank ℂ (U j) := Module.finrank_pos
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U j, inner ℂ u₀ u₀ = (1 : ℂ) := by
    refine ⟨stdOrthonormalBasis ℂ (U j) ⟨0, hpos⟩, ?_⟩
    have := orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (U j)).orthonormal ⟨0, hpos⟩ ⟨0, hpos⟩
    simpa using this
  -- evaluation at `u₀` is injective on `Hom(U_j, V)^G`
  let ev : homInv (r j) R →ₗ[ℂ] V := (LinearMap.applyₗ u₀) ∘ₗ (homInv (r j) R).subtype
  have hev : ∀ f, ev f = (f : U j →ₗ[ℂ] V) u₀ := fun f => rfl
  have hevinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [hev] at hf
    rcases (hr.1 j).2.2 (LinearMap.ker (f : U j →ₗ[ℂ] V)) (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [(mem_homInv_iff _ _ _).mp f.2 g v, hv, map_zero]) with h | h
    · exfalso
      have : u₀ ∈ LinearMap.ker (f : U j →ₗ[ℂ] V) := hf
      rw [h, Submodule.mem_bot] at this
      rw [this, inner_zero_left] at hu₀
      exact zero_ne_one hu₀
    · apply Subtype.ext
      ext a
      have : a ∈ LinearMap.ker (f : U j →ₗ[ℂ] V) := h ▸ Submodule.mem_top
      simpa using this
  let E := LinearEquiv.ofInjective ev hevinj
  let b := stdOrthonormalBasis ℂ (LinearMap.range ev)
  let fk : Fin (finrank ℂ (LinearMap.range ev)) → homInv (r j) R := fun k => E.symm (b k)
  have hEfk : ∀ k, E (fk k) = b k := fun k => E.apply_symm_apply (b k)
  have hfk : ∀ k, (fk k : U j →ₗ[ℂ] V) u₀ = (b k : V) := by
    intro k
    rw [← hev, ← LinearEquiv.ofInjective_apply (h := hevinj), ← hEfk k]
  have hexp : ∀ f : homInv (r j) R,
      f = ∑ k, inner ℂ ((fk k : U j →ₗ[ℂ] V) u₀) ((f : U j →ₗ[ℂ] V) u₀) • fk k := by
    intro f
    apply E.injective
    rw [map_sum]
    simp_rw [map_smul, hEfk, hfk]
    conv_lhs => rw [← (b.sum_repr' (E f))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_inner, LinearEquiv.ofInjective_apply, hev]
  let Θ : V →ₗ[ℂ] (U j ⊗[ℂ] homInv (r j) R) :=
    ∑ k, (TensorProduct.mk ℂ (U j) (homInv (r j) R)).flip (fk k) ∘ₗ
      LinearMap.adjoint ((fk k : homInv (r j) R) : U j →ₗ[ℂ] V)
  have hΘ : ∀ v, Θ v = ∑ k, LinearMap.adjoint ((fk k : homInv (r j) R) : U j →ₗ[ℂ] V) v ⊗ₜ fk k := by
    intro v
    simp [Θ]
  refine ⟨Θ, ?_, ?_⟩
  · intro a f
    rw [hΘ]
    simp_rw [adj_comp_same U R hR r hr j u₀ hu₀ (fk _) f a, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, ← hexp f]
  · intro i hij a f
    rw [hΘ]
    simp_rw [adj_comp_ne U R hR r hr hij (fk _) f a, TensorProduct.zero_tmul, Finset.sum_const_zero]

lemma isotypic_injective (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r) :
    Function.Injective (isotypicMap R U r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply DirectSum.ext_component ℂ
  intro j
  obtain ⟨Θ, hsame, hne⟩ := exists_left_inverse U R hR r hr j
  have hΘ : Θ ∘ₗ isotypicMap R U r =
      DirectSum.component ℂ ι (fun i => U i ⊗[ℂ] homInv (r i) R) j := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro a f
    simp only [LinearMap.comp_apply, isotypicMap_lof]
    rcases eq_or_ne i j with rfl | hij
    · rw [hsame, DirectSum.component.lof_self]
    · rw [hne i hij, DirectSum.component.of, dif_neg hij]
  have := congrArg (fun L => L x) hΘ
  simp only [LinearMap.comp_apply, hx, map_zero] at this
  rw [← this, map_zero]

lemma isotypic_surjective (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r) :
    Function.Surjective (isotypicMap R U r) := by
  rw [← LinearMap.range_eq_top]
  set W := LinearMap.range (isotypicMap R U r) with hWdef
  -- `W` is invariant
  have hWinv : ∀ g, ∀ v ∈ W, R g v ∈ W := by
    intro g v hv
    obtain ⟨x, rfl⟩ := hv
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]; exact W.zero_mem
    | of i t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact W.zero_mem
      | tmul a f =>
        refine ⟨DirectSum.of _ i (r i g a ⊗ₜ f), ?_⟩
        rw [isotypicMap_of, isotypicMap_of]
        exact (mem_homInv_iff _ _ _).mp f.2 g a
      | add t1 t2 h1 h2 =>
        simp only [map_add]
        exact W.add_mem h1 h2
    | add x y hx hy =>
      simp only [map_add]
      exact W.add_mem hx hy
  -- so is its orthogonal complement
  have hWperp : ∀ g, ∀ v ∈ Wᗮ, R g v ∈ Wᗮ := by
    intro g v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    rw [← inner_unitary_inv hR]
    exact hv _ (hWinv g⁻¹ w hw)
  by_contra hWtop
  have hne : Wᗮ ≠ ⊥ := by
    intro h
    exact hWtop (Submodule.orthogonal_eq_bot_iff.mp h)
  classical
  -- a minimal nonzero invariant subspace of `Wᗮ`
  have hex : ∃ n, ∃ M : Submodule ℂ V, M ≠ ⊥ ∧ M ≤ Wᗮ ∧ (∀ g, ∀ v ∈ M, R g v ∈ M) ∧
      finrank ℂ M = n := ⟨_, Wᗮ, hne, le_rfl, hWperp, rfl⟩
  obtain ⟨M, hM0, hMW, hMinv, hMn⟩ := Nat.find_spec hex
  have hmin : ∀ N : Submodule ℂ V, N ≠ ⊥ → N ≤ M → (∀ g, ∀ v ∈ N, R g v ∈ N) → N = M := by
    intro N hN hNM hNinv
    have h1 := Nat.find_min' hex ⟨N, hN, hNM.trans hMW, hNinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hNM (by omega)
  -- transport `M` to a space in `Type`
  let e : M ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ M)) := (stdOrthonormalBasis ℂ M).repr
  let RM : Representation ℂ G M := R.subrepresentation M (fun g v hv => hMinv g v hv)
  have hRM : ∀ g (x : M), ((RM g x : M) : V) = R g (x : V) := fun g x => rfl
  let σ : Representation ℂ G (EuclideanSpace ℂ (Fin (finrank ℂ M))) :=
    { toFun := fun g => e.toLinearEquiv.toLinearMap ∘ₗ RM g ∘ₗ e.symm.toLinearEquiv.toLinearMap
      map_one' := by
        ext u
        simp
      map_mul' := by
        intro g h
        ext u
        simp [map_mul] }
  have hσ : ∀ g u, σ g u = e (RM g (e.symm u)) := fun g u => rfl
  have hσunit : IsUnitaryRep σ := by
    intro g u w
    rw [hσ, hσ, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner,
      hRM, hRM, hR, ← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]
  have hσirr : IsIrreducibleFamily (X := G) ⇑σ := by
    constructor
    · have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM0
      exact e.symm.toEquiv.nontrivial
    · intro S' hS'
      let N : Submodule ℂ V := (S'.comap e.toLinearEquiv.toLinearMap).map M.subtype
      have hNM : N ≤ M := by
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      have hNinv : ∀ g, ∀ v ∈ N, R g v ∈ N := by
        rintro g _ ⟨x, hx, rfl⟩
        refine ⟨RM g x, ?_, rfl⟩
        have := hS' g (e x) hx
        rw [hσ, LinearIsometryEquiv.symm_apply_apply] at this
        exact this
      by_cases hN : N = ⊥
      · left
        rw [eq_bot_iff]
        intro u hu
        have hmem : ((e.symm u : M) : V) ∈ N :=
          ⟨e.symm u, by
            show e (e.symm u) ∈ S'
            rw [LinearIsometryEquiv.apply_symm_apply]
            exact hu, rfl⟩
        rw [hN, Submodule.mem_bot] at hmem
        have h2 : e.symm u = 0 := Subtype.ext hmem
        rw [Submodule.mem_bot]
        simpa using congrArg e h2
      · right
        have hNM' := hmin N hN hNM hNinv
        rw [eq_top_iff]
        intro u _
        have hu : ((e.symm u : M) : V) ∈ N := by
          rw [hNM']
          exact (e.symm u).2
        obtain ⟨x, hx, hxu⟩ := hu
        have hx' : x = e.symm u := Subtype.ext hxu
        have hx'' : e x ∈ S' := hx
        rw [hx', LinearIsometryEquiv.apply_symm_apply] at hx''
        exact hx''
  obtain ⟨i, T, hT⟩ := hr.2.2 _ σ ⟨hσunit, hσirr⟩
  -- an intertwiner `U i → V` with range `M`
  let F : U i →ₗ[ℂ] V := M.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap ∘ₗ T.symm.toLinearMap
  have hF : F ∈ homInv (r i) R := by
    rw [mem_homInv_iff]
    intro g a
    have h1 : T.symm (r i g a) = σ g (T.symm a) := by
      apply T.injective
      rw [LinearEquiv.apply_symm_apply]
      have := congrArg (fun L => L (T.symm a)) (hT g)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
      exact this.symm
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [h1, hσ]
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
    exact hRM g _
  have hMle : M ≤ W := by
    intro v hv
    refine ⟨DirectSum.of _ i (T (e ⟨v, hv⟩) ⊗ₜ ⟨F, hF⟩), ?_⟩
    rw [isotypicMap_of]
    simp [F]
  have hbot : M ≤ W ⊓ Wᗮ := le_inf hMle hMW
  rw [Submodule.inf_orthogonal_eq_bot] at hbot
  exact hM0 (eq_bot_iff.mpr hbot)

end Main

end P2M_76e5e273

open P2M_76e5e273 in
theorem solution {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    {ι : Type*} [DecidableEq ι] (U : ι → Type) [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r) :
    Function.Bijective (isotypicMap R U r) ∧
      ∀ (g : G) (i : ι) (a : U i) (f : homInv (r i) R),
        isotypicMap R U r (DirectSum.of (fun i => U i ⊗[ℂ] homInv (r i) R) i (r i g a ⊗ₜ f)) =
          R g (isotypicMap R U r (DirectSum.of (fun i => U i ⊗[ℂ] homInv (r i) R) i (a ⊗ₜ f))) := by
  refine ⟨⟨isotypic_injective U R hR r hr, isotypic_surjective U R hR r hr⟩, ?_⟩
  intro g i a f
  rw [isotypicMap_of, isotypicMap_of]
  exact (mem_homInv_iff _ _ _).mp f.2 g a
