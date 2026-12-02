-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_geoNum_comp_perm_83131e7ade7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:48.916343+00:00
-- url     : https://prove2.me/submissions/426c5603-297a-45d6-a4e7-142a1bf17e01

import Mathlib
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_b8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedNumberPolynomial
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
import Theorems.hex_36.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_ae1207418c56
import Theorems.hex_1d.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_isMultiHomogIdeal_of_mem_minimalPrimes_1a5a33e9bb16
import Theorems.hex_cc.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedNumberPolynomial_intNum_perm_42358017be47
import Theorems.hex_a6.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Inter_C_charOf_mem_ae3c5b4eba75
import Theorems.hex_97.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_withBot_eq_of_add_one
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_charOf_prime
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCycleExpand
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCycleExpand
theorem _root_.solution {P W : Ideal (MRing (FinTwoTypeFamily κ))} {D : ℕ} (hP : IsArithVar P (D + 1)) {s : MRing (FinTwoTypeFamily κ)}
    {α : Fin 2 → ℕ} (hs : IsMultiHomog s α) (hW : W ∈ divSupp P s) (hv : ¬ IsHorizontal W)
    (v : Fin D → Fin 2 → ℤ) (σ : Equiv.Perm (Fin D)) : geoNum D W (v ∘ σ) = geoNum D W v := by
  have hPp : P.IsPrime := hP.2.1.1
  have hWp : W.IsPrime := hW.1.1.1
  have hsP : s ∉ P := by
    intro hsP
    have h1 := hW.1
    rw [sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hsP), Ideal.minimalPrimes_eq_subsingleton_self,
      Set.mem_singleton_iff] at h1
    exact hv (h1 ▸ hP.2.2.1)
  have hdim : ringKrullDim (MRing (FinTwoTypeFamily κ) ⧸ W) = ((D + Fintype.card (Fin 2) : ℕ) : WithBot ℕ∞) := by
    have h := dim_quot_minimal_add_one P W s hsP hW.1
    rw [hP.2.2.2] at h
    refine ReciprocityTheory.ChartRestriction.G.AI.I1.cyc_withBot_eq_of_add_one (h.trans ?_)
    congr 1
  have hMP : IsMultiProjPrime W := ⟨hWp, isMultiHomogIdeal_of_mem_minimalPrimes hP.2.1.2.1 hs hW.1, hW.2⟩
  have : Fact (charOf W).Prime := ⟨charOf_prime hWp hv⟩
  rw [← Bridge.intNum_map_eq_geoNum (charOf W) D W hMP (Inter.C_charOf_mem W) hdim,
    ← Bridge.intNum_map_eq_geoNum (charOf W) D W hMP (Inter.C_charOf_mem W) hdim,
    MixedNumberPolynomial.intNum_perm]
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCycleExpand
