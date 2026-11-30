-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_monomial_366f2c684fc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:42:26.427421+00:00
-- url     : https://prove2.me/submissions/a6d88d37-b041-4cb4-90e5-b2c5508845e8

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_8d.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_iff_836beb0c24e5
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa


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
theorem _root_.solution (m : (Σ k, ι k) →₀ ℕ) (c : ℂ) :
    IsMultiHomog (monomial m c : MRingOver ℂ ι) (bdeg m) := by
  classical
  rw [isMultiHomog_iff]
  intro n hn
  rw [coeff_monomial] at hn
  split_ifs at hn with h
  · rw [h]
  · exact absurd rfl hn
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
