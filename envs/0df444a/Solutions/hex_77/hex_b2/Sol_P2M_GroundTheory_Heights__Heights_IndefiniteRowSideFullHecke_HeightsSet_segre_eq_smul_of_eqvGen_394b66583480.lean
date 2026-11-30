-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:41.518839+00:00
-- url     : https://prove2.me/submissions/246e2e75-083c-4635-b9a6-e5e20412137f

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
import Theorems.hex_a7.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_smul_e4d14c45c7fe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution {P : Ideal (MRing ι)} {z z' : mcPts P}
    (h : Relation.EqvGen (fun z z' : mcPts P ↦ ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧
      (z' : (Σ k, ι k) → ℂ) = fun p ↦ c p.1 * (z : (Σ k, ι k) → ℂ) p) z z') :
    ∃ t : ℂ, t ≠ 0 ∧ segre (z' : (Σ k, ι k) → ℂ) = t • segre (z : (Σ k, ι k) → ℂ) := by
  induction h with
  | rel a b hab =>
    obtain ⟨c, hc, hb⟩ := hab
    exact ⟨∏ k, c k, Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k, by rw [hb, segre_smul]⟩
  | refl a => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | symm a b _ ih =>
    obtain ⟨t, ht, hab⟩ := ih
    exact ⟨t⁻¹, inv_ne_zero ht, by rw [hab, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
  | trans a b d _ _ ih₁ ih₂ =>
    obtain ⟨t, ht, hab⟩ := ih₁
    obtain ⟨u, hu, hbd⟩ := ih₂
    exact ⟨u * t, mul_ne_zero hu ht, by rw [hbd, hab, smul_smul]⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
