-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrVert.flag_mem_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:29.532644+00:00
-- url     : https://prove2.me/submissions/48cdc11c-1366-403f-b2f6-b16c4a6922bf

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
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_V_eq
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_charZero_of_hodgeCpt
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_mem_regAt_gen
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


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
open Top HodgeCpt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.OrVert
theorem _root_.solution (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (s : CMType H ⊕ CMType H) :
    flagStep Ω (Fl.b s) (labelRk D s) ≤ eigSp 𝔐.ρ (𝔐.emb s) := by
  haveI := Sandwich.charZero_of_hodgeCpt 𝔐
  have hgen : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  let qg : Cpt 𝔐.ξ := ⟨genPt 𝔐.ξ, specializes_rfl⟩
  obtain ⟨U, hU, b, hbs, hbf⟩ := Fl.sub s qg (Set.mem_univ _)
  have hfr := hbf qg (Set.mem_univ _) hU
  have hN : ((∏ p ∈ S, p : ℕ) : Ω) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p hp => (𝔐.S_prime p hp).ne_zero)
  have hug : unitAt 𝔐.ξ qg ((∏ p ∈ S, p : ℕ) : Ω) :=
    ⟨hN, Sandwich.mem_regAt_gen 𝔐 hgen _, Sandwich.mem_regAt_gen 𝔐 hgen _⟩
  have hbe : ∀ j, b j ∈ eigSp 𝔐.ρ (𝔐.emb s) := fun j => by
    have h1 : b j ∈ 𝔐.V s qg := by
      rw [hfr.2]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [Sandwich.V_eq 𝔐 s qg hug] at h1
    exact h1.2
  rw [← hbs]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, -, rfl⟩
  exact hbe k
end GlobalTheory.CompanionTheory.Ar.OrVert
