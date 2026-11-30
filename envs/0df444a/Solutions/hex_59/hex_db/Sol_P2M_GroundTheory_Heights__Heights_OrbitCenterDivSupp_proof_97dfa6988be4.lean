-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_OrbitCenterDivSupp_proof_97dfa6988be4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:04:47.202751+00:00
-- url     : https://prove2.me/submissions/80a4b345-845e-4e51-9e6c-b91380be8bfb

import Mathlib
import Definitions.hex_78.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitCenterDivSupp
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitCenterPrime
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_6b.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCenterDivSuppLemmas
import Definitions.hex_c8.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCenterDivSupp
import Theorems.hex_a7.hex_18.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isMultiHomogIdeal_orbitIdeal_5ad0b5ef0050
import Theorems.hex_04.hex_82.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_ciSup_751a29b2a402
import Theorems.hex_de.hex_28.Thm_P2M_GroundTheory_Heights__Heights_mem_orbitIdeal_iff_of_isMultiHomog_796bb3d2097e
import Theorems.hex_92.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_orbitCenter_le_of_le_ddb16ad53eae


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
namespace GroundTheory.Heights₂.Heights
namespace OrbitCenterDivSupp
theorem _root_.solution (hMI : OrbitCenterMemIff.Statement)
    (hPr : OrbitCenterPrime.Statement) (hSP : SubringPrimeMaximal.Statement) :
    OrbitCenterDivSupp.Statement := by
  intro ι _ _ n x s a hx hs hsW v hsv
  obtain ⟨c, hc⟩ := exists_chart_ciSup x hx v
  have hrel : Geo.IsRelevant (ι := blockIdx n) (orbitCenter x v) := fun k ↦ ⟨c k, fun h ↦ by
    have := (hMI ι n x hx v _ _ ((geoMultiHomog_iff _ _).mpr
      (isWeightedHomogeneous_X ℤ (coordDeg n) ⟨k, c k⟩))).mp h
    simp [evalCone, coordDeg, Pi.single_apply, pow_ite, (hc k).1] at this⟩
  have hW : orbitIdeal x ≤ orbitCenter x v := by
    obtain ⟨S, hS, hspan⟩ := OrbitCurve.isMultiHomogIdeal_orbitIdeal x
    have hSW : ∀ F ∈ S, F ∈ orbitIdeal x := fun F hF ↦ by rw [hspan]; exact Ideal.subset_span hF
    rw [hspan]
    refine Ideal.span_le.mpr fun F hF ↦ ?_
    obtain ⟨d, hd⟩ := hS F hF
    refine Ideal.subset_span ⟨d, hd, ?_⟩
    rw [(mem_orbitIdeal_iff_of_isMultiHomog x F d hd).mp (hSW F hF), map_zero]
    exact Finset.prod_pos fun k _ ↦ pow_pos (hc k).2 _
  refine ⟨⟨⟨hPr ι n x hx v, sup_le hW ((Ideal.span_singleton_le_iff_mem _).mpr hsv)⟩,
    fun Q hQ hle ↦ ?_⟩, hrel⟩
  have := hQ.1
  exact orbitCenter_le_of_le hMI hSP x hx v c hc s a hs hsW Q (le_sup_left.trans hQ.2)
    (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))) hle
end OrbitCenterDivSupp
end GroundTheory.Heights₂.Heights
