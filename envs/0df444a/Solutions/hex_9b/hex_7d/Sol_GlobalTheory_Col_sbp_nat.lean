-- Prove2me | solution 1 for GlobalTheory.Col.sbp_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:55:05.224471+00:00
-- url     : https://prove2.me/submissions/70500a81-da09-4d0a-8a44-66c1517cddda

import Mathlib
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Theorems.hex_42.hex_01.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_binomialAction_binomialSeriesSubOne
import Theorems.hex_a1.hex_80.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_binomialAction_comp_eq_mul
import Theorems.hex_02.hex_0f.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_binomialSeriesSubOne_natCast
import Theorems.hex_0e.hex_31.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_constantCoeff_binomialSeriesSubOne
import Theorems.hex_e0.hex_0c.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_dvd_subst_self
import Theorems.hex_34.hex_9b.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_hasSubst_br_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Polynomial
open GlobalTheory GlobalTheory.Col
variable {R : Type} [CommRing R]
open Formalism.CohomologicalDescent.HeightDescentMinors (br act hasSubst_br_padic binomialSeriesSubOne_natCast binomialAction_comp_eq_mul binomialAction_binomialSeriesSubOne constantCoeff_binomialSeriesSubOne dvd_subst_self)
variable (p : ℕ) [hp : Fact p.Prime] [Algebra ℤ_[p] R]
namespace GlobalTheory.Col
theorem _root_.solution (b : ℕ) : sbp (R := R) p (b : ℤ_[p]) = sb b := by
  unfold sbp sb
  congr 1
  exact binomialSeriesSubOne_natCast p R b
end GlobalTheory.Col
