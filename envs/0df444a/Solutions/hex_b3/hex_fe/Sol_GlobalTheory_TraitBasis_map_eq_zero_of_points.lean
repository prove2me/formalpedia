-- Prove2me | solution 1 for GlobalTheory.TraitBasis.map_eq_zero_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:30:04.230791+00:00
-- url     : https://prove2.me/submissions/070cfa06-60d1-47b6-b84f-a47eb78b66c6

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
import Theorems.hex_ad.hex_cb.Thm_GlobalTheory_TraitBasis_toStk_valF_eq_gs
import Theorems.hex_e1.hex_52.Thm_GlobalTheory_TraitBasis_toStk_eq_cst
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GenericSectionBasis
open GlobalTheory GlobalTheory.TraitBasis
namespace GlobalTheory.TraitBasis
theorem _root_.solution {X B Y : Scheme.{0}} {M : LB X} (π : X ⟶ B) {n : ℕ} (b : Fin n → LB.Sec M)
    {K : Type} [Field K]
    (H : ∀ (x : Sp K ⟶ B) (c : Fin n → K),
      (∀ (g : Sp K ⟶ X) j, g ≫ π = x → ∑ i, c i * valF g _ ((b i).f j) = 0) → c = 0)
    {R : Type} [CommRing R] {χ : Sp R ⟶ B} {p : Y ⟶ Sp R} {r : Y ⟶ X} (hp : IsPullback r p π χ)
    (κ : R →+* K) (c : Fin n → R)
    (h0 : ∀ (g : Sp K ⟶ Y) (z : Sp K) j, g ≫ p = spMap κ → (g ≫ r) z ∈ M.U j →
      ∑ i, cst (g ≫ p) z (c i) * gs (g ≫ r) z (M.U j) ((b i).f j) = 0) (i : Fin n) : κ (c i) = 0 := by
  refine congrFun (H (spMap κ ≫ χ) (fun i => κ (c i)) fun g j hg => ?_) i
  obtain ⟨g', rfl, h₂⟩ : ∃ g' : Sp K ⟶ Y, g' ≫ r = g ∧ g' ≫ p = spMap κ :=
    ⟨hp.lift g (spMap κ) hg, hp.lift_fst _ _ _, hp.lift_snd _ _ _⟩
  let z : Sp K := (default : PrimeSpectrum K)
  by_cases hz : (g' ≫ r) z ∈ M.U j
  · apply (toStk z).injective
    rw [map_zero, ← h0 g' z j h₂ hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, toStk_valF_eq_gs _ _ z hz, toStk_eq_cst, h₂, H1.gs_spec]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [valF, dif_neg (fun h => hz ((top_le_iff_mem _ _ z).1 h)), mul_zero]
end GlobalTheory.TraitBasis
