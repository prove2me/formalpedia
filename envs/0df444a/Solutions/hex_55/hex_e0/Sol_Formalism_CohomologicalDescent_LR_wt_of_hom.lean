-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.wt_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:40:36.850975+00:00
-- url     : https://prove2.me/submissions/4666d809-2303-4c32-b689-53fba680ba31

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_2c.hex_b4.Thm_Formalism_CohomologicalDescent_LR_real_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ)
    (hx' : intQ _ _ x ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)) (μ : Fin (p + q) → ℕ)
    (hμ : IsWeightedHomogeneous (rowW (p + q) (p + q)) x μ) :
    (⟨intQ _ _ x, hx'⟩ : VQ p q w lam2) ∈ (rationalBlockModuleSetting p q w lam2).wt fun a => (μ (idx p q a) : ℤ) := by
  refine (real_weight p q w lam2 _ μ).1 ?_
  intro d hd
  apply hμ
  intro h0
  apply hd
  change coeff d (intQ _ _ x) = 0
  rw [lrc_intQ_apply, coeff_map, h0, map_zero]
end Formalism.CohomologicalDescent.LR
