-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_mem_minimalPrimes_iInf_iff_eeaa22ff60d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:43.073132+00:00
-- url     : https://prove2.me/submissions/c1146440-ce84-4917-bb13-c2d43a12bf53

import Mathlib
import Definitions.hex_6c.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntNumComponents
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_7c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntNumComponents
import Theorems.hex_cd.hex_6b.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_inf
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
theorem _root_.solution {A : Type*} [CommRing A] {J₀ : Ideal A} {S : Finset (Ideal A)}
    (hS : ∀ W ∈ S, W ∈ J₀.minimalPrimes) (Z : Ideal A) :
    Z ∈ (⨅ W ∈ S, W).minimalPrimes ↔ Z ∈ S := by
  have hinf : (⨅ W ∈ S, W) = S.inf id := by rw [Finset.inf_eq_iInf]; rfl
  have key : ∀ Q : Ideal A, Q.IsPrime → (⨅ W ∈ S, W) ≤ Q → ∃ W ∈ S, W ≤ Q := by
    intro Q hQ hle
    rw [hinf] at hle
    exact hQ.inf_le'.mp hle
  constructor
  · intro hZ
    obtain ⟨W, hW, hWZ⟩ := key Z hZ.1.1 hZ.1.2
    have hZW : Z ≤ W := hZ.2 ⟨(hS W hW).1.1, iInf₂_le W hW⟩ hWZ
    rwa [le_antisymm hZW hWZ]
  · intro hZ
    refine ⟨⟨(hS Z hZ).1.1, iInf₂_le Z hZ⟩, fun Q hQ hQZ => ?_⟩
    obtain ⟨W, hW, hWQ⟩ := key Q hQ.1 hQ.2
    exact ((hS Z hZ).2 (hS W hW).1 (hWQ.trans hQZ)).trans hWQ
end GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
