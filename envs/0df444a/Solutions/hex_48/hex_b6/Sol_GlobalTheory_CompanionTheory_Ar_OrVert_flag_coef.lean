-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrVert.flag_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:06:10.398583+00:00
-- url     : https://prove2.me/submissions/523a6ec6-b756-4a8c-b9f5-8ab99253d4b9

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_aa.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationRingCentreInChartStatement
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGenericStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_67.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeEigenProjectorExistsStatement
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCoefficientRatioIntegralStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_a6.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembershipStatement
import Definitions.hex_4a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimesStatement
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_self_mem_flagStep
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open Top
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {Li Li₀ : Type} [AddCommGroup Li] [Module Ω Li] [AddCommGroup Li₀] [Module Ω₀ Li₀]
namespace GlobalTheory.CompanionTheory.Ar.OrVert
theorem _root_.solution {r : ℕ} (b b₀ : Fin r → Li) (hf : ∀ j, flagStep Ω b j = flagStep Ω b₀ j) (k : Fin r) :
    ∃ t : Ω, b k - t • b₀ k ∈ flagStep Ω b₀ k := by
  have h1 : b k ∈ flagStep Ω b₀ ((k : ℕ) + 1) := hf _ ▸ self_mem_flagStep b _ k (Nat.lt_succ_self _)
  have h2 : flagStep Ω b₀ ((k : ℕ) + 1) ≤ flagStep Ω b₀ k ⊔ Submodule.span Ω {b₀ k} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) ≤ k := Nat.lt_succ_iff.1 hl
    rcases hl'.lt_or_eq with h | h
    · exact Submodule.mem_sup_left (self_mem_flagStep b₀ _ l h)
    · have : l = k := Fin.ext h
      subst this
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨x, hx, z, hz, e⟩ := Submodule.mem_sup.1 (h2 h1)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨t, by rw [← e, add_sub_cancel_right]; exact hx⟩
end GlobalTheory.CompanionTheory.Ar.OrVert
