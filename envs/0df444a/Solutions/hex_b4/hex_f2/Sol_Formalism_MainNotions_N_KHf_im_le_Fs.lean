-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.im_le_Fs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:49:39.70194+00:00
-- url     : https://prove2.me/submissions/bfa17993-d475-492e-bff6-3adfba15b087

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_cd.hex_59.Thm_Formalism_MainNotions_N_KHf_fLoc_map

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
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
  (VT VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT w)] [∀ w, Module (D.nd.O i) (VT w)] [∀ w, TopologicalSpace (VT w)]
  [∀ w, IsTopologicalAddGroup (VT w)] [∀ w, ContinuousSMul (D.nd.O i) (VT w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT w)]
  [∀ w, AddCommGroup (VT' w)] [∀ w, Module (D.nd.O i) (VT' w)] [∀ w, TopologicalSpace (VT' w)]
  [∀ w, IsTopologicalAddGroup (VT' w)] [∀ w, ContinuousSMul (D.nd.O i) (VT' w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT' w)]
  (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (VT w) (VT' w))
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (w : ℕ) {T₁ T₂ : Type} [AddCommGroup T₁] [Module (D.nd.O i) T₁] [TopologicalSpace T₁]
    [IsTopologicalAddGroup T₁] [ContinuousConstSMul (D.nd.O i) T₁] [AddCommGroup T₂] [Module (D.nd.O i) T₂]
    (ρ₁ : Representation (D.nd.O i) (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) T₁) (π : T₁ →ₗ[D.nd.O i] T₂)
    (vD : T₂ ≃ₗ[D.nd.O i] (Dat w).T') (hpD : Continuous fun t => vD (π t))
    (heD : ∀ g t, vD (π (resRep ρ₁ (Γn i dc w) g t)) = (Dat w).ρTl' g (vD (π t))) :
    (Hf₁ i dc ρ₁ w).map (Formalism.RepresentationBoundsCohomology.FIN.gRow (Dat w) (resRep ρ₁ (Γn i dc w)) π vD hpD heD) ≤
      Fs i dc VT VT' Dat w := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hx
  let f : T₁ →ₗ[D.nd.O i] VT' w := (Dat w).T'.subtype ∘ₗ vD.toLinearMap ∘ₗ π
  have hf : ∀ g t, f (resRep ρ₁ (Γn i dc w) g t) = (Dat w).ρT' g (f t) := by
    intro g t
    show (((vD (π (resRep ρ₁ (Γn i dc w) g t)) : (Dat w).T') : VT' w)) = _
    rw [heD]
    rfl
  have hmem := fLoc_map i dc (resRep ρ₁ (Γn i dc w)) (Dat w).ρT' f hf _ hz
  show _ ∈ Hf₂ i dc VT VT' Dat w
  refine Submodule.subset_span ⟨ReciprocityTheory.Gal.cocycles1MapOfEquivariant (Dat w).ρTl' (Dat w).ρT' (Dat w).T'.subtype
    continuous_subtype_val (fun _ _ => rfl)
    (ReciprocityTheory.Gal.cocycles1MapOfEquivariant _ _ (vD.toLinearMap ∘ₗ π) hpD heD z), hmem, rfl⟩
end Formalism.MainNotions.N.KHf
