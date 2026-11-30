-- Prove2me | solution 1 for GlobalTheory.FiniteAdm.finite_subset_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:47:01.26997+00:00
-- url     : https://prove2.me/submissions/6a681ac6-d09c-4a20-a307-afa9949fff02

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_FiniteAdm_exists_pow_smul_eq_zero
import Theorems.hex_5a.hex_da.Thm_GlobalTheory_FiniteAdm_tensCoc_mem
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_FiniteAdm_cyclic_mem_adm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_e0.hex_68.Thm_GlobalTheory_AdmLoc_toAmb_injective
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
namespace GlobalTheory.FiniteAdm
theorem _root_.solution (hO : IsOpen (Set.range (algebraMap O LL)))
    (hfin : ∀ c : O, c ≠ 0 → Finite (O ⧸ Ideal.span {c}))
    (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Irreducible Γ.lam) {r : ℕ} (D : TopData n r) (hD : IsTopGal PD emb D Γ)
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (X : Type) [AddCommGroup X] [Module O X] [Finite X]
    (hA : ∃ A : Submodule O (H1 (twCoef Γ.W₀ Γ.χ₁ X) ⊤), adm PD emb Γ D.t D.Ut Γ.W₀ X = A)
    (hmap : ∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Finite Y] (f : Y →ₗ[O] X)
      (c : H1 (twCoef Γ.W₀ Γ.χ₁ Y) ⊤), c ∈ adm PD emb Γ D.t D.Ut Γ.W₀ Y →
        coefH1 Γ.W₀ Γ.χ₁ f c ∈ adm PD emb Γ D.t D.Ut Γ.W₀ X) :
    (finiteSelmer PD Γ.T₀.L Γ.χ₁ X : Set _) ⊆ adm PD emb Γ D.t D.Ut Γ.W₀ X := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨a, ha, hX⟩ := exists_pow_smul_eq_zero hlam.not_isUnit X
  have h0 := pow_ne_zero a hlam.ne_zero
  haveI := hfin _ h0
  rintro c ⟨y, hy⟩
  have key : ((tensAmb Γ.T₀.L Γ.χ₁ X).comp ((latticeFiniteCohomology PD (twLattice Γ.T₀.L Γ.χ₁⁻¹)).subtype.rTensor X)) y ∈
      A.map (toAmb (twCoef Γ.W₀ Γ.χ₁ X)) := by
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | tmul κ x =>
      obtain ⟨_, z, hz, rfl⟩ := κ
      have hY : ∀ x : O ⧸ Ideal.span {Γ.lam ^ a}, Γ.lam ^ a • x = 0 := fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      have h1 := hmap _ (cycMap hX x) _ (cyclic_mem_adm hext htw Γ hlam D hD hε z hz.2 ha
        (tensCoc_mem hO Γ.T₀ Γ.χ₁ h0 hY z 1))
      rw [hA] at h1
      refine ⟨_, h1, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk (tensCoc Γ.T₀.L Γ.χ₁ X z x)
      congr 1
      funext g
      change (evT (twLattice Γ.T₀.L Γ.χ₁⁻¹) g z : ↥Γ.T₀.L.T) ⊗ₜ[O] ((1 : O) • x) =
        (evT (twLattice Γ.T₀.L Γ.χ₁⁻¹) g z : ↥Γ.T₀.L.T) ⊗ₜ[O] x
      rw [one_smul]
  obtain ⟨c', hc', h⟩ := key
  rw [hA, ← toAmb_injective _ (h.trans hy)]
  exact hc'
end GlobalTheory.FiniteAdm
