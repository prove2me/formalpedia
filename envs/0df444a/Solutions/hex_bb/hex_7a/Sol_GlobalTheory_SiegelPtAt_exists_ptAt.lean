-- Prove2me | solution 1 for GlobalTheory.SiegelPtAt.exists_ptAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:28.482872+00:00
-- url     : https://prove2.me/submissions/914c2d3b-7e94-4b28-a33b-849b1c7068d3

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ae.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSquareRootWeilPairingStandardStatement
import Definitions.hex_93.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUnimodularRiemannFormStatement
import Definitions.hex_5f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeLiftOfLevelSectionStatement
import Definitions.hex_45.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBasisCongrLevelModStatement
import Definitions.hex_a1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelPeriodOfSymplecticBasisStatement
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolUnifCompLinearEquivExistsStatement
import Definitions.hex_16.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodTorusComplexPointSiegelFamily
import Theorems.hex_2b.hex_3e.Thm_GlobalTheory_SiegelPtAt_levels_pull
import Theorems.hex_54.hex_85.Thm_GlobalTheory_SiegelPtAt_perLev_of_level
import Theorems.hex_b0.hex_16.Thm_GlobalTheory_SiegelPtAt_sqrt_at_point
import Theorems.hex_b2.hex_80.Thm_GlobalTheory_T_siegel_square_root_weil_pairing_standard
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM GlobalTheory.KeyFam
open GlobalTheory GlobalTheory.SiegelPtAt
theorem solution : ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ p : Sp ℂ ⟶ F.X, p ≫ F.s = spMap σ → ∃ τ : Matrix (Fin h) (Fin h) ℂ, PtAt F.univ p τ := by
  intro h k K _ ζ σ F _ hk hodd hζ p hp
  obtain ⟨P, φ, hsq⟩ := sqrt_at_point h k K ζ σ F hk hζ p
  obtain ⟨lev, hlev, add, tors⟩ := levels_pull F.univ p P φ hsq
  have weil := GlobalTheory.T.siegel_square_root_weil_pairing_standard h k K ζ σ F.X F.s F.univ p P φ lev hk hodd hζ hp hsq hlev add tors
  obtain ⟨τ, hτ⟩ := perLev_of_level h k P lev hsq.2.1 (by omega) add tors weil
  exact ⟨τ, P, lev, φ, hτ, hsq, hlev⟩
