-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.admissible_coefRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:37.239393+00:00
-- url     : https://prove2.me/submissions/f556c83b-8ce6-4af7-8617-e2fca31b24cf

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_a9.hex_9b.Thm_GlobalTheory_TopSteps_StdAdm_finite_tensor
import Theorems.hex_32.hex_53.Thm_GlobalTheory_TopSteps_StdAdm_lTensor_coefRep
import Theorems.hex_b5.hex_9b.Thm_GlobalTheory_TopSteps_StdAdm_admissible_of_surjective
import Theorems.hex_71.hex_2f.Thm_GlobalTheory_AdmLoc_IsStab_sup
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O}
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [CharZero LL] {t : ℕ}
    {Ut : ZMod n → Multiset ℤ} (hc : QuotSum PD emb Γ t Ut) {T : LocLat G Qp LL O} (hT : Full PD emb Γ t Ut T)
    {M : Type} [AddCommGroup M] [Module O M] (W : Representation O G M) (q : ↥T.L.T →ₗ[O] M)
    (hq : Function.Surjective q) (hg : ∀ g x, q (latRep T.L g x) = W g (q x))
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : Admissible PD emb Γ t Ut (coefRep W X) := by
  have := finite_lat T
  have : Module.Finite O M := Module.Finite.of_surjective q hq
  have key : ∀ (N : Submodule O X), N.FG → Admissible PD emb Γ t Ut (coefRep W ↥N) := by
    intro N hN
    induction N, hN using Submodule.fg_induction with
    | singleton x =>
      have : Finite (M ⊗[O] ↥(O ∙ x)) := finite_tensor
      let x' : ↥(O ∙ x) := ⟨x, Submodule.mem_span_singleton_self x⟩
      refine admissible_of_surjective hT _ (((TensorProduct.mk O M ↥(O ∙ x)).flip x').comp q) ?_ ?_
      · intro y
        induction y using TensorProduct.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | add a b ha hb =>
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨b, rfl⟩ := hb
          exact ⟨a + b, map_add _ _ _⟩
        | tmul m y =>
          obtain ⟨m, rfl⟩ := hq m
          obtain ⟨y, hy⟩ := y
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
          refine ⟨a • m, ?_⟩
          change q (a • m) ⊗ₜ[O] x' = q m ⊗ₜ[O] (a • x')
          rw [map_smul, smul_tmul]
      · intro g y
        change q (latRep T.L g y) ⊗ₜ[O] x' = coefRep W _ g (q y ⊗ₜ[O] x')
        rw [hg, coefRep_tmul]
    | sup N₁ N₂ _ _ h₁ h₂ =>
      refine (hc _ _ _ _).1 (((Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).lTensor M).coprod
        ((Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).lTensor M)) ?_ ?_ ((hc _ _ _ _).2 h₁ h₂)
      · rintro g ⟨a, b⟩
        change LinearMap.lTensor M _ (coefRep W _ g a) + LinearMap.lTensor M _ (coefRep W _ g b) =
          coefRep W _ g (LinearMap.lTensor M _ a + LinearMap.lTensor M _ b)
        rw [lTensor_coefRep, lTensor_coefRep, map_add]
      · intro y
        induction y using TensorProduct.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | add a b ha hb =>
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨b, rfl⟩ := hb
          exact ⟨a + b, map_add _ _ _⟩
        | tmul m y =>
          obtain ⟨y, hy⟩ := y
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          refine ⟨(m ⊗ₜ[O] ⟨a, ha⟩, m ⊗ₜ[O] ⟨b, hb⟩), ?_⟩
          rw [LinearMap.coprod_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← tmul_add]
          rfl
  have hfin : Module.Finite O X := Module.Finite.of_finite
  exact (hc _ _ _ _).1 ((⊤ : Submodule O X).subtype.lTensor M) (lTensor_coefRep W _)
    (LinearMap.lTensor_surjective M fun x => ⟨⟨x, trivial⟩, rfl⟩) (key ⊤ Module.Finite.fg_top)
end GlobalTheory.TopSteps.StdAdm
