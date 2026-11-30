-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.UnitIn.sub_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:30.476976+00:00
-- url     : https://prove2.me/submissions/4ce610fa-786a-41de-8360-aa32463af2e0

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_43.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_isUnit_sub_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
namespace UnitIn
theorem _root_.solution {R : Subring Ω} [IsLocalRing R] {ϖ d c : Ω} (hϖ : ϖ ∈ R) (hn : ¬ UnitIn R ϖ)
    (hd : UnitIn R d) (hc : c ∈ R) : UnitIn R (d - ϖ * c) := by
  have h1 : d - ϖ * c ∈ R := sub_mem hd.2.1 (mul_mem hϖ hc)
  have h2 : ϖ * c ∈ R := mul_mem hϖ hc
  have h3 : IsUnit ((⟨d - ϖ * c, h1⟩ : R) + ⟨ϖ * c, h2⟩) := by
    have : (⟨d - ϖ * c, h1⟩ : R) + ⟨ϖ * c, h2⟩ = ⟨d, hd.2.1⟩ := Subtype.ext (by simp)
    rw [this]
    exact (isUnit_sub_iff _).2 hd
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h3 with h | h
  · exact (isUnit_sub_iff _).1 h
  · exfalso
    have : (⟨ϖ * c, h2⟩ : R) = ⟨ϖ, hϖ⟩ * ⟨c, hc⟩ := rfl
    rw [this] at h
    exact hn ((isUnit_sub_iff _).1 (isUnit_of_mul_isUnit_left h))
end UnitIn
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
