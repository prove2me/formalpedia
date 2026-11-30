-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:49.652291+00:00
-- url     : https://prove2.me/submissions/1f4f8618-8ddd-423d-95b2-c43648dca95d

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
import Theorems.hex_82.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] {n : ℕ}
    (ζ : Fin n → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) (g : Fin n → A) (hg : ∀ j, g j ∈ p) :
    ∑ j, ζ j * (g j : Ω) ≠ 1 := by
  intro hsum
  obtain ⟨b, hb, hbζ⟩ := exists_common_denom_locIn A p ζ hζ
  apply hb
  have hkey : (b : Ω) = ∑ j, (b : Ω) * ζ j * g j := by
    calc (b : Ω) = b * ∑ j, ζ j * g j := by rw [hsum, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  have key : b = ∑ j, (⟨_, hbζ j⟩ : A) * g j := by
    apply Subtype.ext
    push_cast
    exact hkey
  rw [key]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hg j)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
