-- Prove2me | solution 1 for GlobalTheory.LocFinIso.isSemisimpleModule_repD_of_locally_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:12.056281+00:00
-- url     : https://prove2.me/submissions/bb6282c8-902a-402a-946f-90cef6efd693

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
import Theorems.hex_91.hex_d8.Thm_GlobalTheory_LocFinIso_isSemisimple_of_unitary_model
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_LocFinIso_inner_toEuclideanLin_of_unitary
import Theorems.hex_49.hex_c4.Thm_GlobalTheory_LocFinIso_smul_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso
open scoped InnerProductSpace
namespace GlobalTheory.LocFinIso
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K), (∀ k ∈ K, k⁻¹ ∈ K) → ∀ (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D), (∀ x ∈ D, ∃ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), LinearIndependent ℂ b ∧ (∀ i, b i ∈ D) ∧ x ∈ Submodule.span ℂ (Set.range b) ∧ (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) ∧ (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ)) → IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule := by
  intro G _ K V _ _ ρ D h1 hmul _hinv hst hloc
  set π := repD ρ D K h1 hmul hst with hπ

  have hspan : ∀ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ),
      (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) →
      ∀ k ∈ K, ∀ y ∈ Submodule.span ℂ (Set.range b), ρ k y ∈ Submodule.span ℂ (Set.range b) := by
    intro m b A hact k hk y hy
    have hle : Submodule.span ℂ (Set.range b) ≤ (Submodule.span ℂ (Set.range b)).comap (ρ k) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      rw [hact k hk j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hle hy

  let Wsub : ∀ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ),
      (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) →
      Submodule (MonoidAlgebra ℂ (subK K h1 hmul)) π.asModule := fun m b A hact =>
    { carrier := {u | ((π.asModuleEquiv u : D) : V) ∈ Submodule.span ℂ (Set.range b)}
      add_mem' := fun {u w} hu hw => by
        rw [Set.mem_setOf_eq] at hu hw ⊢
        rw [map_add, Submodule.coe_add]; exact Submodule.add_mem _ hu hw
      zero_mem' := by
        rw [Set.mem_setOf_eq]
        rw [map_zero, Submodule.coe_zero]; exact Submodule.zero_mem _
      smul_mem' := fun a u hu => by
        rw [Set.mem_setOf_eq] at hu ⊢
        rw [hπ, smul_val]
        exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (hspan m b A hact κ κ.2 _ hu) }

  have hW : ∀ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ)
      (hact : ∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i),
      LinearIndependent ℂ b → (∀ i, b i ∈ D) → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) →
      IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (Wsub m b A hact) := by
    intro m b A hact hli hbD hun
    let vec : EuclideanSpace ℂ (Fin m) → V := fun e => ∑ i, e i • b i
    have vecD : ∀ e, vec e ∈ D := fun e => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbD i)
    have vecS : ∀ e, vec e ∈ Submodule.span ℂ (Set.range b) := fun e =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let gfun : EuclideanSpace ℂ (Fin m) → Wsub m b A hact := fun e =>
      ⟨π.asModuleEquiv.symm ⟨vec e, vecD e⟩, by
        show ((π.asModuleEquiv (π.asModuleEquiv.symm ⟨vec e, vecD e⟩) : D) : V) ∈
          Submodule.span ℂ (Set.range b)
        rw [LinearEquiv.apply_symm_apply]
        exact vecS e⟩
    have gval : ∀ e, ((π.asModuleEquiv (gfun e : π.asModule) : D) : V) = vec e := by
      intro e; simp [gfun]
    have gext : ∀ (u w : Wsub m b A hact),
        ((π.asModuleEquiv (u : π.asModule) : D) : V) = ((π.asModuleEquiv (w : π.asModule) : D) : V) → u = w := by
      intro u w h
      exact Subtype.ext (π.asModuleEquiv.injective (Subtype.ext h))
    let g : EuclideanSpace ℂ (Fin m) →+ Wsub m b A hact := AddMonoidHom.mk' gfun (by
      intro e f
      apply gext
      rw [Submodule.coe_add, map_add, Submodule.coe_add, gval, gval, gval]
      simp [vec, add_smul, Finset.sum_add_distrib])

    have hg : ∀ e, g e = gfun e := fun e => rfl
    have hbij : Function.Bijective g := by
      constructor
      · intro e f hef
        rw [hg, hg] at hef
        have h := congrArg (fun u : Wsub m b A hact => ((π.asModuleEquiv (u : π.asModule) : D) : V)) hef
        simp only [gval] at h
        have h0 : ∑ i, (e i - f i) • b i = 0 := by
          simp only [vec] at h
          simp [sub_smul, Finset.sum_sub_distrib, h]
        have := Fintype.linearIndependent_iff.mp hli _ h0
        ext i
        exact sub_eq_zero.mp (this i)
      · intro u
        have hu : ((π.asModuleEquiv (u : π.asModule) : D) : V) ∈ Submodule.span ℂ (Set.range b) := u.2
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
        refine ⟨WithLp.toLp 2 c, ?_⟩
        apply gext
        rw [hg, gval, ← hc]
    have hint : ∀ (κ : subK K h1 hmul) (c : ℂ) (e : EuclideanSpace ℂ (Fin m)),
        MonoidAlgebra.single κ c • g e = g (c • Matrix.toEuclideanLin (A κ) e) := by
      intro κ c e
      apply gext
      rw [Submodule.coe_smul, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_single, hg, hg, gval, LinearMap.smul_apply, Submodule.coe_smul,
]
      have hρ : ((π κ (π.asModuleEquiv (gfun e : π.asModule)) : D) : V) = ρ κ (vec e) := by
        rw [← gval]; rfl
      rw [hρ]
      simp only [vec, map_sum, map_smul, hact κ κ.2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [vec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm (e.ofLp x)]
    exact isSemisimple_of_unitary_model (fun κ => Matrix.toEuclideanLin (A κ))
      (fun κ => inner_toEuclideanLin_of_unitary _ (hun κ κ.2)) g hbij hint
  choose m b A hli hbD hx hact hun using hloc
  let p : π.asModule → Submodule (MonoidAlgebra ℂ (subK K h1 hmul)) π.asModule := fun u =>
    Wsub (m _ (π.asModuleEquiv u).2) (b _ (π.asModuleEquiv u).2) (A _ (π.asModuleEquiv u).2)
      (hact _ (π.asModuleEquiv u).2)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p)
    (fun u => hW _ _ _ (hact _ (π.asModuleEquiv u).2) (hli _ _) (hbD _ _) (hun _ _)) ?_
  rw [Submodule.eq_top_iff']
  intro u
  refine Submodule.mem_iSup_of_mem u ?_
  show ((π.asModuleEquiv u : D) : V) ∈ Submodule.span ℂ (Set.range (b _ (π.asModuleEquiv u).2))
  exact hx _ _
end GlobalTheory.LocFinIso
