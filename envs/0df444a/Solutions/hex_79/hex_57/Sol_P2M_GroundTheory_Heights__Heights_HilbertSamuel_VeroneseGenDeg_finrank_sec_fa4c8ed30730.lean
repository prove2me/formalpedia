-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_sec_fa4c8ed30730
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:18.330827+00:00
-- url     : https://prove2.me/submissions/e44d3237-d82e-490d-aeb4-cce20f084a5f

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Theorems.hex_95.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_homog_e3f5aa7b7113
import Theorems.hex_07.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6
import Theorems.hex_c3.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_aeval_t_injective_24c2299a57f8
import Theorems.hex_93.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
theorem _root_.solution (D n : ℕ) :
    Module.finrank ℤ (sec ℤ (Veronese.x D) n) = (2 * n + D).choose D := by
  have h1 : sec ℤ (Veronese.x D) n = sec ℤ (Veronese.t D) (2 * n) := by
    rw [SectionsRank.sec_eq_span, SectionsRank.sec_eq_span, range_alt, ← pow_mul]
  rw [h1, ← finrank_homog D (2 * n)]
  exact (Submodule.equivMapOfInjective _ (aeval_t_injective D) _).finrank_eq.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
