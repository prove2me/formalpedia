-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.eq_hom_of_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:58:00.780168+00:00
-- url     : https://prove2.me/submissions/8a81e47e-ea80-4841-af31-4ad8988268b8

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_TopSteps_ChiOne_cl_mem_hom
import Theorems.hex_e4.hex_26.Thm_GlobalTheory_TopSteps_ChiOne_cl_sub
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_TopSteps_ChiOne_coefH1_cl
import Theorems.hex_4a.hex_4f.Thm_GlobalTheory_TopSteps_ChiOne_eq_zero_of_comb
import Theorems.hex_d6.hex_36.Thm_GlobalTheory_TopSteps_ChiOne_exists_cl
import Theorems.hex_92.hex_25.Thm_GlobalTheory_TopSteps_ChiOne_exists_map_res
import Theorems.hex_18.hex_62.Thm_GlobalTheory_TopSteps_ChiOne_isLcHom_unr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
end Gen
end GlobalTheory.TopSteps.ChiOne
end
end
section
noncomputable section
namespace GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
end Gen
end GlobalTheory.TopSteps.ChiOne
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [IsLocalRing O]
    (hm : IsLocalRing.maximalIdeal O = Ideal.span {Γ.lam}) [Finite (resK Γ)]
    (I : Subgroup G) (F : G) (ν : G →* Multiplicative ℤ_[l]) (hν : Continuous ν) (hI : ∀ σ ∈ I, ν σ = 1)
    (hF : ν F = Multiplicative.ofAdd 1)
    (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      ∃ B : Submodule O (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤), A X = B)
    (hmap : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X]
      (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X')
      (c : H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤),
      (c ∈ A X → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X') ∧
      (Function.Injective f → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X' → c ∈ A X))
    (hres : ∀ (s : ℕ) (c : Fin s → H1 (twCoef (Γ.Wchi 1) Γ.χ₁ (resK Γ)) ⊤), (∀ a, c a ∈ A (resK Γ)) →
      IndepMod Γ.lam c → s ≤ 1)
    (hunr : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], homModInertia Γ X I ⊆ A X)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : A X = homModInertia Γ X I := by
  have hmax : (Ideal.span {Γ.lam}).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal O
  refine Set.Subset.antisymm ?_ (hunr X)
  intro c hc
  obtain ⟨f, hf, rfl⟩ := exists_cl Γ c
  have hu : IsLcHom (fun g => algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F) :=
    isLcHom_unr ν hν (f F)
  have huI : ∀ g ∈ I, algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F = 0 := by
    intro g hg
    simp [hI g hg]
  set h : G → X := fun g => f g - algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F with hh_eq
  have hh : IsLcHom h := hf.sub hu
  have hhF : h F = 0 := by simp [hh_eq, hF]
  have hclu : cl Γ _ hu ∈ A X := hunr X (cl_mem_hom Γ hu I huI)
  obtain ⟨B, hB⟩ := hsub X
  have hclh : cl Γ h hh ∈ A X := by
    have hd : cl Γ h hh = cl Γ f hf - cl Γ _ hu := cl_sub Γ hf hu
    rw [hB] at hc hclu ⊢
    rw [hd]
    exact B.sub_mem hc hclu
  have hzero : ∀ g, h g = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨g₀, hg₀⟩ := hne
    set Y : Submodule O X := Submodule.span O (Set.range h) with hY_eq
    have hY : ∀ g, h g ∈ Y := fun g => Submodule.subset_span ⟨g, rfl⟩
    set hY' : G → ↥Y := fun g => ⟨h g, hY g⟩ with hY'_eq
    have hYlc : IsLcHom hY' := by
      refine ⟨?_, fun a b => Subtype.ext (hh.2 a b)⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq h).1 hh.1 x] with y hy
      exact Subtype.ext hy
    have : Nontrivial ↥Y := ⟨⟨hY' g₀, 0, fun e => hg₀ (congrArg Subtype.val e)⟩⟩
    obtain ⟨φ, hφ⟩ := exists_map_res hm ↥Y
    have hex : ∃ g, φ (hY' g) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hφ
      have hle : Y ≤ (LinearMap.ker φ).map Y.subtype := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, rfl⟩
        exact Submodule.mem_map.2 ⟨hY' g, hall g, rfl⟩
      apply LinearMap.ext
      intro y
      obtain ⟨y', hy', hyy⟩ := Submodule.mem_map.1 (hle y.2)
      have hyy' : y' = y := Subtype.ext hyy
      rw [← hyy']
      simpa using hy'
    obtain ⟨g₁, hg₁⟩ := hex
    have hclY : cl Γ hY' hYlc ∈ A ↥Y := by
      refine (hmap ↥Y X Y.subtype (cl Γ hY' hYlc)).2 Y.injective_subtype ?_
      rw [coefH1_cl]
      exact hclh
    have hc1 : cl Γ _ (hYlc.map φ) ∈ A (resK Γ) := by
      have := (hmap ↥Y (resK Γ) φ (cl Γ hY' hYlc)).1 hclY
      rwa [coefH1_cl] at this
    have hu1 : IsLcHom (fun g => algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • (1 : resK Γ)) :=
      isLcHom_unr ν hν 1
    have hc0 : cl Γ _ hu1 ∈ A (resK Γ) :=
      hunr (resK Γ) (cl_mem_hom Γ hu1 I (fun g hg => by simp [hI g hg]))
    have hmk : ∀ a : O, algebraMap O (resK Γ) a = 0 ↔ Γ.lam ∣ a := fun a => by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hle := hres 2 ![cl Γ _ hu1, cl Γ _ (hYlc.map φ)] ?_ ?_
    · omega
    · intro a
      fin_cases a
      · simpa using hc0
      · simpa using hc1
    · intro x hx
      rw [Fin.sum_univ_two] at hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      have hcomb := eq_zero_of_comb Γ hu1 (hYlc.map φ) (x 0) (x 1) hx
      have h0 : Γ.lam ∣ x 0 := by
        have := hcomb F
        have hYF : hY' F = 0 := Subtype.ext hhF
        simp only [hF, toAdd_ofAdd, map_one, hYF, map_zero, Algebra.smul_def, mul_one, mul_zero,
          add_zero] at this
        exact (hmk _).1 this
      have h1 : Γ.lam ∣ x 1 := by
        have := hcomb g₁
        rw [Algebra.smul_def (x 0), (hmk _).2 h0, zero_mul, zero_add, Algebra.smul_def] at this
        exact (hmk _).1 ((mul_eq_zero.1 this).resolve_right hg₁)
      intro a
      fin_cases a
      · simpa using h0
      · simpa using h1
  apply cl_mem_hom Γ hf I
  intro g hg
  have h1 : f g - algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F = 0 := hzero g
  rw [sub_eq_zero] at h1
  rw [h1, huI g hg]
