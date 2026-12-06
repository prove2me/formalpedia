-- Prove2me | solution 1 for GlobalTheory.T.splitPlaceLocalComponent_exists_unique_class
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:43.92785+00:00
-- url     : https://prove2.me/submissions/39d7e0ed-e707-46c8-9075-1d999b083e58

import Mathlib
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_63.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClassStatement
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CuspRep_CompUniq_isotypic
import Theorems.hex_65.hex_c5.Thm_GlobalTheory_LocCompSplit_exists_local
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_LocCompSplit_gl_map_map_symm
import Theorems.hex_00.hex_26.Thm_GlobalTheory_LocCompSplit_gl_map_symm_map
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_LocCompSplit_isIrreducible_comp_of_surjective
import Theorems.hex_e3.hex_b9.Thm_GlobalTheory_LocCompSplit_rtOf_irreducible
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_SplitComplHomeo_exists_complEquiv
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_SplitEmb_exists_hom_trivOutside_loc
import Theorems.hex_1f.hex_44.Thm_GlobalTheory_SplitLocComm_commute_of_loc_eq_one
import Theorems.hex_ce.hex_97.Thm_GlobalTheory_SplitLocEq_eq_of_trivOutside_of_loc_eq
import Theorems.hex_2b.hex_15.Thm_GlobalTheory_SplitPlaceExt_eq_of_w_eq
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_splitPlace_completion_equiv_unique
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
theorem exists_isLocS {n : ℕ} (π : NG.AutRep L n) (s : SplitPlace L) : ∃ σ, IsLocS π.S s σ := by
  obtain ⟨e, he1, he2⟩ := GlobalTheory.SplitEmb.exists_hom_trivOutside_loc L n s
  obtain ⟨i, hi, hi', hiL⟩ := GlobalTheory.SplitComplHomeo.exists_complEquiv L s
  obtain ⟨σ₀, T, hTi, hTm, hTe⟩ := exists_local π s e he1 he2
  let ψ : GL (Fin n) (s.w.adicCompletion L) →* GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)) :=
    Matrix.GeneralLinearGroup.map i.symm.toRingHom
  have hψc : Continuous ψ := Continuous.units_map _ (continuous_id.matrix_map hi')
  have hψs : Function.Surjective ψ := fun g => ⟨Matrix.GeneralLinearGroup.map i.toRingHom g, gl_map_symm_map i g⟩
  let σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)) :=
    ⟨σ₀.V, σ₀.ρ.comp ψ, fun v => (σ₀.smooth v).preimage hψc, isIrreducible_comp_of_surjective σ₀.ρ ψ hψs σ₀.irr⟩
  refine ⟨σ, i, T, hi, hiL, hTi, hTm, fun x hx a => ?_⟩
  show T (σ₀.ρ (ψ (Matrix.GeneralLinearGroup.map i.toRingHom (s.loc n x))) a) = _
  rw [gl_map_symm_map i, hTe, GlobalTheory.SplitLocEq.eq_of_trivOutside_of_loc_eq L n s _ _ (he1 _) hx (he2 _)]
end GlobalTheory.LocCompSplit
end
end
section
noncomputable section
open Topology
namespace GlobalTheory.CuspRep
variable {G : Type} [Group G]
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
namespace GlobalTheory.SmGL
section Groth
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [local instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
end Groth
end GlobalTheory.SmGL
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
theorem isLocS_unique {n : ℕ} (π π' : NG.AutRep L n) (s : SplitPlace L)
    (σ σ' : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L))) (hπ : π.Iso π')
    (hσ : IsLocS π.S s σ) (hσ' : IsLocS π'.S s σ') : σ'.cl = σ.cl := by
  classical
  obtain ⟨i, T, hi, hiL, hTi, hTm, hTe⟩ := hσ
  obtain ⟨i', T', hi', hiL', hTi', hTm', hTe'⟩ := hσ'
  obtain rfl := GlobalTheory.splitPlace_completion_equiv_unique L s i' i hi' hi hiL' hiL
  obtain ⟨e, he1, he2⟩ := GlobalTheory.SplitEmb.exists_hom_trivOutside_loc L n s
  obtain ⟨-, T0, hT0⟩ := hπ
  let φ : GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)) →* GL (Fin n) (s.w.adicCompletion L) :=
    Matrix.GeneralLinearGroup.map i'.toRingHom
  have hφ : Function.Surjective φ := fun h => ⟨Matrix.GeneralLinearGroup.map i'.symm.toRingHom h, gl_map_map_symm i' h⟩
  have hirr : ∀ (τ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L))), Representation.IsIrreducible (τ.ρ.comp φ) :=
    fun τ => isIrreducible_comp_of_surjective τ.ρ φ hφ τ.irr
  have hloc : ∀ g, Matrix.GeneralLinearGroup.map i'.toRingHom (s.loc n (e g)) = φ g := fun g => by rw [he2]
  let F : Representation.IntertwiningMap (σ.ρ.comp φ) ((rtOf π).comp e) :=
    ⟨T.codRestrict π.S hTm, fun g => LinearMap.ext fun a => Subtype.ext (by
      show T (σ.ρ (φ g) a) = NG.rt L n (e g) (T a)
      rw [← hloc]
      exact hTe (e g) (he1 g) a)⟩
  have hT0s : ∀ (h : GAf L n) (y : π'.S) (hy : NG.rt L n h (y : GAf L n → π'.W) ∈ π'.S),
      T0.symm ⟨NG.rt L n h y, hy⟩ = rtOf π h (T0.symm y) := by
    intro h y hy
    apply T0.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hT0 h (T0.symm y) (rtOf π h (T0.symm y)) rfl, LinearEquiv.apply_symm_apply]
  have hT'e : ∀ g a, T' (σ'.ρ (φ g) a) = NG.rt L n (e g) (T' a) := fun g a => by
    rw [← hloc]
    exact hTe' (e g) (he1 g) a
  let F' : Representation.IntertwiningMap (σ'.ρ.comp φ) ((rtOf π).comp e) :=
    ⟨T0.symm.toLinearMap ∘ₗ T'.codRestrict π'.S hTm', fun g => LinearMap.ext fun a => by
      have h1 : (⟨T' (σ'.ρ (φ g) a), hTm' _⟩ : π'.S) = ⟨NG.rt L n (e g) (T' a), (hT'e g a) ▸ hTm' _⟩ :=
        Subtype.ext (hT'e g a)
      show T0.symm ⟨T' (σ'.ρ (φ g) a), hTm' _⟩ = rtOf π (e g) (T0.symm ⟨T' a, hTm' a⟩)
      rw [h1]
      exact hT0s (e g) ⟨T' a, hTm' a⟩ _⟩
  have hnt : ∀ (τ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L))), Nontrivial τ.V :=
    fun τ => ((GlobalTheory.CuspRep.isIrreducible_iff τ.ρ).1 τ.irr).1
  have hF0 : F ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := @exists_ne σ.V (hnt σ) 0
    apply ha
    apply hTi
    rw [map_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun h a)
  have hF'0 : F' ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := @exists_ne σ'.V (hnt σ') 0
    apply ha
    apply hTi'
    rw [map_zero]
    have h2 := DFunLike.congr_fun h a
    have h3 : T0.symm ⟨T' a, hTm' a⟩ = 0 := h2
    have h4 := congrArg (fun y => ((T0 y : π'.S) : GAf L n → π'.W)) h3
    simpa using h4
  have hcomm : ∀ (x : GAf L n), ∃ u, ∀ y, Commute ((e u)⁻¹ * x) (e y) := fun x =>
    ⟨s.loc n x, fun y => GlobalTheory.SplitLocComm.commute_of_loc_eq_one L n s _ _ (by rw [map_mul, map_inv, he2, inv_mul_cancel]) (he1 y)⟩
  obtain ⟨-, hiso⟩ := GlobalTheory.CuspRep.CompUniq.isotypic (GAf L n) _ π.S σ.V σ'.V (rtOf π) e (σ.ρ.comp φ) (σ'.ρ.comp φ)
    (rtOf_irreducible π) (hirr σ) (hirr σ') hcomm F hF0
  obtain ⟨E⟩ := hiso F' hF'0
  let E2 : σ.ρ.Equiv σ'.ρ := Representation.Equiv.mk' ⟨E.toLinearEquiv.toLinearMap, fun h => by
      obtain ⟨g, rfl⟩ := hφ h
      exact E.isIntertwining' g⟩ E.invFun E.left_inv E.right_inv
  exact GlobalTheory.SmGL.IrrRep.cl_eq_iff.2 ⟨E2.symm⟩
end GlobalTheory.LocCompSplit
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π : NG.AutRep L n) (s : SplitPlace L),
    ∃ σ, IsLocS π.S s σ ∧ ∀ (π' : NG.AutRep L n) (s' : SplitPlace L) (h : s'.w = s.w) σ', π.Iso π' →
      IsLocS π'.S s' σ' → HEq σ'.cl σ.cl := by
  intro L _ _ _ n π s
  obtain ⟨σ, hσ⟩ := exists_isLocS π s
  refine ⟨σ, hσ, fun π' s' h σ' hπ hσ' => ?_⟩
  obtain rfl := GlobalTheory.SplitPlaceExt.eq_of_w_eq L s s' h
  exact heq_of_eq (isLocS_unique π π' s' σ σ' hπ hσ hσ')
end GlobalTheory.LocCompSplit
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π : NG.AutRep L n) (s : SplitPlace L), ∃ σ, IsLocS π.S s σ ∧ ∀ (π' : NG.AutRep L n) (s' : SplitPlace L) (h : s'.w = s.w) σ', π.Iso π' → IsLocS π'.S s' σ' → HEq σ'.cl σ.cl := by
  first | exact @GlobalTheory.LocCompSplit.main | exact GlobalTheory.LocCompSplit.main | (intros; apply GlobalTheory.LocCompSplit.main <;> assumption)
