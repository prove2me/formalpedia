-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.kappa_nonneg_and_mean_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:21.639221+00:00
-- url     : https://prove2.me/submissions/9a715fe1-4e9c-49e4-a1bc-bc93e4a6b696

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_09.hex_c6.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_goodReps
import Theorems.hex_80.hex_28.Thm_Formalism_MainNotions_AuxBlock8_Pf_inBand_of_inBand0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (Cm : ℝ) (h8 : adm8 D L X K Cm) (N : NumMean D L K Cm)
    (hI : RestHypI X K) (hρ : rho D K L.sc ≤ rhoB D K L.sc) (p : ℕ) (hc : Cand D L K p) (hp : L.sc.p0 D.R.k ≤ (p : ℝ)) (t0 : HH D)
    (ht0 : t0 ∈ goodReps X p) :
    (∀ a b, 0 ≤ X.kapI p (addOrderOf (hP D p)) (topsPos D p t0) a b) ∧
    meanLoc D K L.sc (addOrderOf (hP D p)) (topsPos D p t0) (X.kapI p (addOrderOf (hP D p)) (topsPos D p t0)) ≤
      Cm * ((topsPos D p t0).card : ℝ) * (N1 L.sc : ℝ) / L.sc.x ^ (Scale.A / 2) := by
  have hg := (mem_goodReps ht0).2
  refine h8 p (addOrderOf (hP D p)) hc.1 (topsPos D p t0) hg N.second_level_lt_good_bound ?_ hp hc.2.1 ?_ (hI p hc hp t0 ht0)
  · have h2 : (3 * Gp L.sc : ℝ) ≤ (addOrderOf (hP D p) : ℝ) := N.Gp.trans hc.2.2.2.1
    exact_mod_cast h2
  · intro h0
    exact hc.2.2.2.2 hp (inBand_of_inBand0 D K L.sc hρ p h0)
end Formalism.MainNotions.AuxBlock8.Pf
