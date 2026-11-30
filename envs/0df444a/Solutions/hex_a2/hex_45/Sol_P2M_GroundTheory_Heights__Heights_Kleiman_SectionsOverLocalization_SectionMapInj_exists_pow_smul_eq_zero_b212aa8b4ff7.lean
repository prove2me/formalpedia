-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_pow_smul_eq_zero_b212aa8b4ff7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:49:37.408574+00:00
-- url     : https://prove2.me/submissions/5acab655-64a2-45f8-814b-05707c4ca3bf

import Mathlib
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_98.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowSmulEqZero
import Theorems.hex_39.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_dvd_pow_of_mem_cellMon_d46650c83e76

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon IsMGraded)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
theorem _root_.solution (c : ∀ k, ι k) {t : MRingOver S ι} (ht : t ∈ cellMon S (chartCell c).1) {y : M}
    (hy : t • y = 0) : ∃ n : ℕ, chartMon S c ^ n • y = 0 := by
  obtain ⟨n, q, hq⟩ := dvd_pow_of_mem_cellMon c ht
  exact ⟨n, by rw [hq, mul_comm, mul_smul, hy, smul_zero]⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
