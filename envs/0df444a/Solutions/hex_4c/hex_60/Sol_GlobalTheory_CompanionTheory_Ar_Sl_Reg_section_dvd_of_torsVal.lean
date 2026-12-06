-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:21:38.395604+00:00
-- url     : https://prove2.me/submissions/532afbcb-27f4-45cd-b41f-7689cecff2e3

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_91.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomainStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherianStatement
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDivisibleStatement
import Definitions.hex_b8.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLiftStatement
import Definitions.hex_87.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberFieldStatement
import Definitions.hex_14.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointLineBundleUnitStatement
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominator
import Theorems.hex_fb.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_point_bound
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_valR_sc
import Theorems.hex_5b.hex_b1.Thm_GlobalTheory_T_group_scheme_integral_noetherian
import Theorems.hex_34.hex_66.Thm_GlobalTheory_T_line_bundle_section_divisible
import Theorems.hex_24.hex_bb.Thm_GlobalTheory_T_prime_ideal_extension_local_domain
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (n : ℕ) (s : Out.H0 D.t.PP.L n) (d : 𝓞 L), d ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP s y N T → IsIntegral ℤ (T / c d ^ (N ^ 2))) → ∃ s' : Out.H0 D.t.PP.L n, ∀ j, s.f j = constFn D.t.G.hom _ d * s'.f j := by
  intro E _ _ _ H L _ _ D n s d hd Hy
  have hS := D.t.semi
  obtain ⟨hInt, hring⟩ := GlobalTheory.T.group_scheme_integral_noetherian L D.t.G hS
  haveI := hInt
  have hδ : sc D.t.G.hom ⊤ d ≠ 0 := by
    intro h0
    let e : Sp (𝓞 L) ⟶ D.t.G.left := η[D.t.G].left
    have he : e ≫ D.t.G.hom = spMap (RingHom.id (𝓞 L)) := by
      have : e ≫ D.t.G.hom = 𝟙 _ := Over.w η[D.t.G]
      rw [this]; simp [spMap]
    have := valR_sc e D.t.G.hom (RingHom.id _) he ⊤ (fun _ _ => trivial) d
    rw [h0, map_zero] at this
    exact hd this.symm
  obtain ⟨s', hs'⟩ := GlobalTheory.T.line_bundle_section_divisible D.t.G.left (𝓞 L) D.t.G.hom _ s d hδ (by
    intro j W hWU hW
    obtain ⟨i₀, rfl⟩ : ∃ i₀, j = fun _ => i₀ := ⟨j 0, funext fun k => congrArg j (Subsingleton.elim _ _)⟩
    by_cases hne : (W : Set D.t.G.left).Nonempty
    · obtain ⟨hNo, hft, hp⟩ := hring W hW
      haveI : Nonempty W := hne.to_subtype
      exact GlobalTheory.T.prime_ideal_extension_local_domain (𝓞 L) Γ(D.t.G.left, W) (sc D.t.G.hom W) hft hp _ d hd fun m hm =>
        point_bound D n s d hd Hy i₀ W hW hWU m hm
    · have hW0 : W = ⊥ := by
        ext x
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hx => hne ⟨x, hx⟩
      subst hW0
      haveI : Subsingleton Γ(D.t.G.left, ⊥) := inferInstance
      exact ⟨0, Subsingleton.elim _ _⟩)
  exact ⟨s', hs'⟩
