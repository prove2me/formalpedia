-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_proof_78416c246b0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:27:22.469633+00:00
-- url     : https://prove2.me/submissions/47f8fd1c-c3e7-41a4-b7b7-b870c5733c6f

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
import Theorems.hex_51.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_multAt_eq_of_mul_d231b01d55f1
import Theorems.hex_83.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mem_minimalPrimes_iff_fb915f0c60c4
import Theorems.hex_d3.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
import Theorems.hex_b4.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mul_mem_of_sup_fc58f75fb6b3
import Theorems.hex_df.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2
import Theorems.hex_b3.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3
import Theorems.hex_f4.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3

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
open TwoBlockHorizDiv
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockHorizDiv
theorem _root_.solution : TwoBlockHorizDiv.Statement := by
  intro Ω _ _ κ _ x B c l hsp hl W hW
  have hiff : IsRelevant W → ∀ Q : Ideal (MRing (FinTwoTypeFamily κ)), Q.IsPrime → Q ≤ W →
      (twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l} ≤ Q ↔
        twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c} ≤ Q) := by
    intro hr Q hQ hQW
    have hH : IsHorizontal Q := by
      unfold IsHorizontal at hW ⊢
      exact le_bot_iff.mp (hW ▸ Ideal.comap_mono hQW)
    have hR : IsRelevant Q := fun k => (hr k).imp fun i hi h => hi (hQW h)
    exact sup_le_iff_of_horiz hsp hl hQ hH hR
  refine ⟨⟨fun ⟨hm, hr⟩ => ⟨(mem_minimalPrimes_iff (hiff hr)).1 hm, hr⟩,
    fun ⟨hm, hr⟩ => ⟨(mem_minimalPrimes_iff (hiff hr)).2 hm, hr⟩⟩, ?_⟩
  rintro ⟨hm, hr⟩
  have : W.IsPrime := hm.1.1
  obtain ⟨i₀, hi₀⟩ := hr 0
  obtain ⟨j₀, hj₀⟩ := hr 1
  obtain ⟨d, hd0, hd⟩ := den_rel (c := c) (l := l) hl
  refine multAt_eq_of_mul W (t₁ := (d : MRing (FinTwoTypeFamily κ)) * X ⟨1, j₀⟩) (t₂ := X ⟨0, i₀⟩) ?_ hi₀ ?_ ?_
  · intro h
    rcases Ideal.IsPrime.mem_or_mem ‹W.IsPrime› h with h1 | h1
    · exact intCast_not_mem hW hd0 h1
    · exact hj₀ h1
  · refine mul_mem_of_sup le_sup_left ?_
    have : (d : MRing (FinTwoTypeFamily κ)) * X ⟨1, j₀⟩ * twoBlockDen c = (d : MRing (FinTwoTypeFamily κ)) * X ⟨0, c⟩ * X ⟨1, j₀⟩ := by
      rw [twoBlockDen]; ring
    rw [this]
    exact hd j₀
  · exact mul_mem_of_sup le_sup_left (num_rel hsp hl i₀)
end TwoBlockHorizDiv
end GroundTheory.Heights₂.Heights.HilbertSamuel
