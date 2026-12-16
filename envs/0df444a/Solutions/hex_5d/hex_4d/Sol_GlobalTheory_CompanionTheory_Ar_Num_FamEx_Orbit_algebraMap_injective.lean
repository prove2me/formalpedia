-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit.algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:58:55.029853+00:00
-- url     : https://prove2.me/submissions/f9900840-5e48-4ba0-88e2-2a9f38759a70

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_c6.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_EqOfSpecializes
import Definitions.hex_02.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnramifiedPrimeIdempotent
import Definitions.hex_01.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeBound
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_ThetaReal_algebraMap_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit
variable {Ω : Type} [Field Ω] {A : Type} [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω]
  {m : Ideal A} [m.IsPrime] {O : Type} [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω]
  [IsScalarTower A O Ω]
include m
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit
theorem _root_.solution : Function.Injective (algebraMap O Ω) := by
  have hA : Function.Injective (algebraMap A Ω) := IsIntegralClosure.algebraMap_injective A ℤ Ω
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
  have h1 : algebraMap O Ω (IsLocalization.mk' O a s) * algebraMap A Ω (s : A) = algebraMap A Ω a := by
    rw [IsScalarTower.algebraMap_apply A O Ω, IsScalarTower.algebraMap_apply A O Ω a, ← map_mul,
      IsLocalization.mk'_spec]
  rw [hx, zero_mul] at h1
  have h2 : a = 0 := hA (by rw [← h1, map_zero])
  rw [h2, IsLocalization.mk'_zero]
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit
