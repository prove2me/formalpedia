-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_ratio_mem_chartRing_797d3b1fa061
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:45:57.140138+00:00
-- url     : https://prove2.me/submissions/bff612dd-ba6b-4916-bb11-1cd07290388a

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver mIdealOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
  {J : Ideal (MRingOver S ι)}
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (i : Fin (N + 1)) (p : Kleiman.Poly S N) :
    aeval (fun j => baseVec y k₀ e j / baseVec y k₀ e i) p ∈
      ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y k₀ e) i := by
  unfold ReciprocityTheory.ChartRestriction.G.Geo.chartRing
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
