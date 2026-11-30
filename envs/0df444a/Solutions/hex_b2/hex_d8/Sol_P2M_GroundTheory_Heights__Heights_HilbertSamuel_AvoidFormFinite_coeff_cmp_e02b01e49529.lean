-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_coeff_cmp_e02b01e49529
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:52.746179+00:00
-- url     : https://prove2.me/submissions/2911b34c-0cba-4676-9355-31e3d911565e

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_94.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_weight_wt_15d1caae0e33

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution (D : K → ℕ) (p : MRingOver ℂ ι) (m : (Σ k, ι k) →₀ ℕ) :
    coeff m (cmp D p) = if bdeg m = D then coeff m p else 0 := by
  classical
  rw [cmp, coeff_weightedHomogeneousComponent, weight_wt]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
