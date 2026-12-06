-- Prove2me | solution 1 for GlobalTheory.AdTh.PhaseMap.proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:23:45.585492+00:00
-- url     : https://prove2.me/submissions/a07ff26d-aaa5-4c7f-bdf2-876c707bce4b

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_06.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSourceStatement
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasis
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfIntertwinesUpToScalar
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuum
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorNeZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_77.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionFirst
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2e.hex_d8.Thm_GlobalTheory_AdTh_scalar_of_intertwines_up_to_scalar
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.PhaseMap
namespace GlobalTheory.AdTh.PhaseMap
theorem _root_.solution {Γ M N : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Nontrivial M]
    [AddCommGroup N] [Module ℂ N] (ρ : Γ →* Module.End ℂ M) (S : Set Γ) (hS : Subgroup.closure S = ⊤)
    (htr : ∀ γ ∈ S, LinearMap.trace ℂ M (ρ γ) ≠ 0)
    (hirr : ∀ U : Submodule ℂ M, (∀ γ, U.map (ρ γ) ≤ U) → U = ⊥ ∨ U = ⊤) (A B : M →ₗ[ℂ] N)
    (heq : ∀ γ, ∃ (s : N →ₗ[ℂ] N) (c : ℂ), (∀ w, A (ρ γ w) = s (A w)) ∧ ∀ w, B (ρ γ w) = c • s (B w))
    (w z : M) (hwz : A w = B z) (hne : B z ≠ 0) : ∃ a : ℂ, (∀ x, A x = a • B x) ∧ a • w = z := by
  choose s c hA hB using heq
  have hAi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    refine (hirr _ fun γ => ?_).resolve_right fun h => hne ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : A x = 0 := hx
      show A _ = 0
      rw [hA, hx', map_zero]
    · rw [← hwz]
      exact (h ▸ Submodule.mem_top : w ∈ LinearMap.ker A)
  have hBi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot]
    refine (hirr _ fun γ => ?_).resolve_right fun h => hne ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : B x = 0 := hx
      show B _ = 0
      rw [hB, hx', map_zero, smul_zero]
    · exact (h ▸ Submodule.mem_top : z ∈ LinearMap.ker B)
  have hc : ∀ γ, c γ ≠ 0 := fun γ h => hne (by
    have h1 := hB γ (ρ γ⁻¹ z)
    rw [h, zero_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h1
    exact h1)
  have hs : ∀ γ x, s γ (B x) = B ((c γ)⁻¹ • ρ γ x) := fun γ x => by
    rw [map_smul, hB, smul_smul, inv_mul_cancel₀ (hc γ), one_smul]
  have hr : ∀ x, A x ∈ LinearMap.range B := by
    have h : (LinearMap.range B).comap A = ⊤ := by
      refine (hirr _ fun γ => ?_).resolve_left fun h => hne ?_
      · rintro _ ⟨x, ⟨y, hy⟩, rfl⟩
        exact ⟨_, by rw [hA, ← hy, hs]⟩
      · have hw : w ∈ (LinearMap.range B).comap A := ⟨z, hwz.symm⟩
        rw [h, Submodule.mem_bot] at hw
        rw [← hwz, hw, map_zero]
    exact fun x => (h ▸ Submodule.mem_top : x ∈ (LinearMap.range B).comap A)
  let T : M →ₗ[ℂ] M := (LinearEquiv.ofInjective B hBi).symm.toLinearMap ∘ₗ A.codRestrict _ hr
  have hT : ∀ x, B (T x) = A x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective B hBi).apply_symm_apply ⟨A x, hr x⟩)
  obtain ⟨a, ha⟩ := GlobalTheory.AdTh.scalar_of_intertwines_up_to_scalar Γ M ρ S hS htr hirr T (fun γ => (c γ)⁻¹)
    (fun x y h => hAi (by rw [← hT, ← hT, h])) fun γ x => hBi (by rw [hT, hA, ← hT, hs])
  exact ⟨a, fun x => by rw [← hT, ha, map_smul], hBi (by rw [← ha, hT, hwz])⟩
end GlobalTheory.AdTh.PhaseMap
