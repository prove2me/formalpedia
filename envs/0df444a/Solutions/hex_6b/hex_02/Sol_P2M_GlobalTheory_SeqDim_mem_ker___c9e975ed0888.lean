-- Prove2me | solution 1 for P2M_GlobalTheory_SeqDim_mem_ker___c9e975ed0888
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:20:13.548224+00:00
-- url     : https://prove2.me/submissions/c47a27df-62c4-49d6-ae64-8bbe835a4250

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRingsStatement
import Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
import Theorems.hex_30.hex_49.Thm_GlobalTheory_SeqDim_incl_apply
import Theorems.hex_a5.hex_2a.Thm_P2M_GlobalTheory_SeqDim__VB_incl_708e7d6f77ec
import Theorems.hex_6e.hex_33.Thm_P2M_GlobalTheory_SeqDim__V_incl_mem_c21ebdf139dc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
section abelian₂
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
end abelian₂
end Gen
end GlobalTheory.SeqDim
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.SeqDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
theorem solution (hρ : ∀ x, Continuous fun g => ρ g x)
    (hker : ∀ x : V ⊗[Qp] B, φVB PD (LL := LL) (V := V) x = x →
      ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) 0 → ∃ v : V, x = v ⊗ₜ[Qp] (1 : B))
    (x : E PD ρ) :
    x ∈ LinearMap.ker (Λ PD ρ hinj) ↔ (x : V ⊗[Qp] B) ∈ LinearMap.range (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) := by
  rw [LinearMap.mem_ker, Λ, LinearMap.prod_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (x : V ⊗[Qp] B) - φVB PD (LL := LL) (V := V) x = 0 := congrArg Subtype.val h1
    have h2' := (Submodule.Quotient.mk_eq_zero _).1 h2
    rw [Submodule.mem_comap] at h2'
    obtain ⟨v, hv⟩ := hker x (sub_eq_zero.1 h1').symm (by
      have := (FilV PD (LL := LL) (V := V) 0).add_mem (dE_spec PD ρ hinj x) h2'
      simpa using this)
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, hv⟩
    rw [incl_apply] at hv
    constructor
    · apply Subtype.ext
      change (x : V ⊗[Qp] B) - φVB PD (LL := LL) (V := V) x = 0
      rw [← hv, φVB_incl, sub_self]
    · apply (Submodule.Quotient.mk_eq_zero _).2
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      have h := (FilV PD (LL := LL) (V := V) 0).sub_mem (ιV_incl_mem PD (LL := LL) v) (dE_spec PD ρ hinj x)
      rw [← hv] at h
      simpa using h
