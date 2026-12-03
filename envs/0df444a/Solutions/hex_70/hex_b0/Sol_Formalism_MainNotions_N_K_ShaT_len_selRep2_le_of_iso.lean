-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.len_selRep2_le_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:55:33.660154+00:00
-- url     : https://prove2.me/submissions/af52a0c2-4f1b-44e4-bc9d-b20851bbe4e7

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_a3.hex_60.Def_Formalism_AdmissibleDesigns_SmulEval
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Theorems.hex_01.hex_05.Thm_Formalism_MainNotions_N_K_ShaT_h1Map_mk
import Theorems.hex_59.hex_2f.Thm_Formalism_MainNotions_N_K_ShaT_h1Map_mem_selRep2
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {R G M M' : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (ρ : Representation R G M) (ρ' : Representation R G M') (h : RepIso ρ ρ')
    {V VS : Type} (J : V → Subgroup G) (JS : VS → Subgroup G)
    (D : ℕ → Subgroup G) (Iq : ∀ w, Subgroup (D w)) (qs P : Finset ℕ) :
    Module.length R ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P) ≤
      Module.length R ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P) := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g m, (e.symm : M' →ₗ[R] M) (ρ' g m) = ρ g ((e.symm : M' →ₗ[R] M) m) := by
    intro g m
    apply e.injective
    show e (e.symm (ρ' g m)) = e (ρ g (e.symm m))
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  have hinv : ∀ x, h1Map ρ' ρ (e.symm : M' →ₗ[R] M) he' (h1Map ρ ρ' (e : M →ₗ[R] M') he x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      rw [h1Map_mk, h1Map_mk]
      congr 1
      exact Subtype.ext (funext fun g => e.symm_apply_apply _)
  let F := (h1Map ρ ρ' (e : M →ₗ[R] M') he).restrict
    (p := selRep2 ρ J JS D (Fsha ρ D Iq qs) P) (q := selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P)
    (fun x hx => h1Map_mem_selRep2 ρ ρ' _ he J JS D Iq qs P hx)
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    have h1 := congrArg Subtype.val hab
    rw [LinearMap.restrict_coe_apply, LinearMap.restrict_coe_apply] at h1
    have h2 := congrArg (h1Map ρ' ρ (e.symm : M' →ₗ[R] M) he') h1
    rwa [hinv, hinv] at h2
  exact Module.length_le_of_injective F hF
end Formalism.MainNotions.N.K.ShaT
