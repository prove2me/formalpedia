-- Prove2me | solution 1 for GlobalTheory.AdmFinite.adm_eq_H1fX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:41.200114+00:00
-- url     : https://prove2.me/submissions/7597520b-7eb6-4528-8fdf-d98d7bec9e64

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
import Theorems.hex_1e.hex_e5.Thm_GlobalTheory_AdmFinite_subset_of_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
    (Γ : GalData G Qp LL O) (t d : ℕ) (Ut : ZMod n → Multiset ℤ)
open GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
namespace GlobalTheory.AdmFinite
theorem _root_.solution (hO : IsDomain O) (hdvr : IsDiscreteValuationRing O) (hl : Irreducible Γ.lam)
    (hf1 : Module.Free O (HH Γ)) (hf2 : Module.Finite O (HH Γ))
    (hC : ∃ C : Submodule O (HH Γ), IsCompl (Hf PD Γ) C) (hd : Module.finrank O ↥(Hf PD Γ) = d)
    (hT : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], TensIso Γ.T₀.L Γ.χ₁ X)
    (hmap : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X] (X' : Type) [AddCommGroup X'] [Module O X']
      [Finite X'] (f : X →ₗ[O] X') (c : H1 (twCoef Γ.W₀ Γ.χ₁ X) ⊤),
      (c ∈ adm PD emb Γ t Ut Γ.W₀ X → coefH1 Γ.W₀ Γ.χ₁ f c ∈ adm PD emb Γ t Ut Γ.W₀ X') ∧
      (Function.Injective f → coefH1 Γ.W₀ Γ.χ₁ f c ∈ adm PD emb Γ t Ut Γ.W₀ X' → c ∈ adm PD emb Γ t Ut Γ.W₀ X))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      ∃ A : Submodule O (H1 (twCoef Γ.W₀ Γ.χ₁ X) ⊤), adm PD emb Γ t Ut Γ.W₀ X = A)
    (hF : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      (finiteSelmer PD Γ.T₀.L Γ.χ₁ X : Set _) ⊆ adm PD emb Γ t Ut Γ.W₀ X)
    (hk : ∀ (s : ℕ) (c : Fin s → H1 (twCoef Γ.W₀ Γ.χ₁ (resK Γ)) ⊤),
      (∀ a, c a ∈ adm PD emb Γ t Ut Γ.W₀ (resK Γ)) → IndepMod Γ.lam c → s ≤ d)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] :
    adm PD emb Γ t Ut Γ.W₀ X = (finiteSelmer PD Γ.T₀.L Γ.χ₁ X : Set _) := by
  obtain ⟨C, hC⟩ := hC
  exact subset_of_bound Γ.T₀.L Γ.χ₁ hl hC hT (fun X _ _ => adm PD emb Γ t Ut Γ.W₀ X)
    (fun X X' _ _ _ _ _ _ f c => hmap X X' f c) hsub hF (fun s c hc hi => (hk s c hc hi).trans hd.ge) X
end GlobalTheory.AdmFinite
