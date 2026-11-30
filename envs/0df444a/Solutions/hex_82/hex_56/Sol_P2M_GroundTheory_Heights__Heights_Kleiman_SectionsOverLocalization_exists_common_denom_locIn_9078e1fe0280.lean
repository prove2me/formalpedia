-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:29.371021+00:00
-- url     : https://prove2.me/submissions/eb60b84a-e6c3-44c4-84f4-055f8d0ccba4

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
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
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] {ι' : Type*}
    [Fintype ι'] (ζ : ι' → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) :
    ∃ b : A, b ∉ p ∧ ∀ j, (b : Ω) * ζ j ∈ A := by
  classical
  have h : ∀ j, ∃ b : A, b ∉ p ∧ (b : Ω) * ζ j ∈ A := fun j => locIn_le_fracSubring A p (hζ j)
  choose b hb hbζ using h
  refine ⟨∏ j, b j, fun hmem => ?_, fun j => ?_⟩
  · obtain ⟨j, _, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp)).mp hmem
    exact hb j hj
  · have key : ((∏ j', b j' : A) : Ω) * ζ j =
        ((∏ j' ∈ Finset.univ.erase j, b j' : A) : Ω) * ((b j : Ω) * ζ j) := by
      rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)]
      push_cast
      ring
    rw [key]
    exact A.mul_mem (Subtype.prop _) (hbζ j)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
