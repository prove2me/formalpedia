-- Prove2me | solution 1 for GlobalTheory.KaBaseChange.torsSq_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:58:42.937304+00:00
-- url     : https://prove2.me/submissions/01043991-421d-4ce3-aea4-8711de79edc7

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TorsSqMap
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitude
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaBaseChange
namespace GlobalTheory.KaBaseChange
theorem _root_.solution {R Ix : Type} [CommRing R] [Fintype Ix] [DecidableEq Ix] (deg : Ix → ℕ) (D : Matrix Ix Ix R)
    (ga : Ix → Rˣ) (t : R) (H : TorsSq deg D t) :
    TorsSq deg (Matrix.diagonal (fun p => (ga p : R)) * D * Matrix.diagonal (fun p => (((ga p)⁻¹ : Rˣ) : R)))
      (t * ((∏ p : {p // Even (deg p)}, (ga p.1 : R)) * ∏ p : {p // ¬ Even (deg p)}, (((ga p.1)⁻¹ : Rˣ) : R)) ^ 2) := by
  obtain ⟨h, h₁, h₂, e, rfl⟩ := H
  set G := Matrix.diagonal (fun p => (ga p : R)) with hG
  set G' := Matrix.diagonal (fun p => (((ga p)⁻¹ : Rˣ) : R)) with hG'
  have hGG : G * G' = 1 := by
    rw [hG, hG', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    simp
  have hGG' : G' * G = 1 := mul_eq_one_comm.mp hGG
  refine ⟨G * h * G', fun p q hpq => ?_, ?_, e, ?_⟩
  · rw [hG, hG', Matrix.mul_diagonal, Matrix.diagonal_mul, h₁ p q hpq, mul_zero, zero_mul]
  · calc G * D * G' * (G * h * G') + G * h * G' * (G * D * G')
        = G * (D * (G' * G) * h + h * (G' * G) * D) * G' := by noncomm_ring
      _ = 1 := by rw [hGG', Matrix.mul_one, Matrix.mul_one, h₂, Matrix.mul_one, hGG]
  · have e₁ : G * D * G' + G * h * G' = G * (D + h) * G' := by noncomm_ring
    have e₂ : (G * (D + h) * G').submatrix (fun p : {p // Even (deg p)} => p.1) (fun p => (e p).1) =
        Matrix.diagonal (fun p : {p // Even (deg p)} => (ga p.1 : R)) *
          (D + h).submatrix (fun p : {p // Even (deg p)} => p.1) (fun p => (e p).1) *
          Matrix.diagonal (fun p : {p // Even (deg p)} => (((ga (e p).1)⁻¹ : Rˣ) : R)) := by
      ext p q
      simp only [hG, hG', Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [e₁, e₂, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Equiv.prod_comp e (fun p => (((ga p.1)⁻¹ : Rˣ) : R))]
    ring
end GlobalTheory.KaBaseChange
