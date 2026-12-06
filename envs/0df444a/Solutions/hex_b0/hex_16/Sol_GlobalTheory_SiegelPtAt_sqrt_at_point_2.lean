-- Prove2me | solution 2 for GlobalTheory.SiegelPtAt.sqrt_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:45.782786+00:00
-- url     : https://prove2.me/submissions/f69a33f2-acdf-471b-86c6-2dd0249f025a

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
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_2a.hex_6d.Thm_GlobalTheory_SiegelNearby_exists_etale_sqrt
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_SiegelNearby_exists_polPB
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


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
namespace GlobalTheory.SiegelPtAt
theorem _root_.solution (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ) (hk : 3 ≤ k)
    (hζ : σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k)) (p : Sp ℂ ⟶ F.X) :
    ∃ (P : Out.PolAV (Sp ℂ)) (φ : P.A.left ⟶ F.univ.A.left), SqOf P F.univ p φ := by
  have hL := GlobalTheory.abelianSchemeLaws_all.1
  have hζ' : IsUnit ζ := IsUnit.mk0 _ fun e => Complex.exp_ne_zero _ (by rw [← hζ, e, map_zero])
  obtain ⟨R, _, π, p₁, Q₁, φ₁, -, rfl, hQ₁, -⟩ := GlobalTheory.SiegelNearby.exists_etale_sqrt hL σ F (by omega) hζ' p
  obtain ⟨P, ψ, hpb⟩ := GlobalTheory.SiegelNearby.exists_polPB hL.polBaseChange Q₁ p₁
  exact ⟨P, ψ ≫ φ₁, (sqOf_calculus h k K ζ _ _ _ F.s F.univ π).1 p₁ Q₁ P φ₁ ψ hQ₁ hpb⟩
end GlobalTheory.SiegelPtAt
