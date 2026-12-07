-- Prove2me | solution 1 for PositivityTheory.Xgn.line_function_place_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:24.172411+00:00
-- url     : https://prove2.me/submissions/74116080-7240-4951-8e83-454285787729

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_1b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormLeOneIffLogValuation
import Definitions.hex_8c.hex_b5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_KappaIntegralBound
import Definitions.hex_db.hex_6e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineFunctionPlaceValuation
import Theorems.hex_03.hex_75.Thm_PositivityTheory_Xgn_PlaceValuation_exists_place
import Theorems.hex_77.hex_7c.Thm_PositivityTheory_Xgn_PlaceValuation_place_unique
import Theorems.hex_fc.hex_bc.Thm_PositivityTheory_Xgn_PlaceValuation_log_norm_ne_zero
import Theorems.hex_15.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_nval_flat_rule
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) [NumberField c.F] (Z : Formalism.L2.Pj.Comp Xo c) (τ : GlobalTheory.AllWt.Psi H) (s : Formalism.L2.Pj.Rul Xo c) (φ : FrameFn Xo c) (ρ : HeightOneSpectrum (𝓞 c.F) → ℝ), IsLineFn (Z : Set (Xo.XF c)) τ.1 φ → Reads (Z : Set (Xo.XF c)) τ.1 s φ → (∀ (p : Nat.Primes) (κ : c.F →+* ℂ_[p]) (la : HeightOneSpectrum (𝓞 c.F)) (π : c.F), (∀ a : c.F, la.valuation c.F a ≤ 1 ↔ ‖κ a‖ ≤ 1) → la.valuation c.F π = WithZero.exp (-1 : ℤ) → HasFinNorm (Z : Set (Xo.XF c)) τ.1 φ p κ (ρ la * Real.log ‖κ π‖)) → ∀ la, ∀ v ∈ GlobalTheory.FlatLine.valOn Z la, v s = (ρ la : EReal) := by
  intro E _ _ _ H D l Xo c _ Z τ s φ ρ hφ hs hN la v hv
  choose pl hpl using fun (p : Nat.Primes) (κ : c.F →+* ℂ_[p]) => PositivityTheory.Xgn.PlaceValuation.exists_place p κ
  choose un hun using fun la : HeightOneSpectrum (𝓞 c.F) => la.valuation_exists_uniformizer c.F
  obtain ⟨⟨_, T, io, e, ho, y, hy, eta, -, rfl⟩, rfl⟩ := hv
  letI := io.toAlgebra
  obtain ⟨p, κ, hκ, hval⟩ := GlobalTheory.CompanionTheory.Ar.Flat.nval_flat_rule E H D l Xo c (Z : Set (Xo.XF c)) τ.1 φ s
    (fun p κ => ρ (pl p κ) * Real.log ‖κ (un (pl p κ))‖) τ.2 hφ hs
    (fun p κ => hN p κ (pl p κ) _ (hpl p κ) (hun _)) la T io e y (GlobalTheory.AllWt.ptF y.1) ho hy.1
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (by rintro _ ⟨x, rfl⟩; exact hy.2 x)
  have hla : pl p κ = la := PositivityTheory.Xgn.PlaceValuation.place_unique (hpl p κ) hκ
  refine (hval (un la) (hun la)).trans ?_
  rw [hla, mul_div_assoc, div_self (PositivityTheory.Xgn.PlaceValuation.log_norm_ne_zero hκ (hun la)), _root_.mul_one]
end PositivityTheory.Xgn
