-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.lri_coe_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:01:41.485265+00:00
-- url     : https://prove2.me/submissions/b2b062ec-bc61-4ce6-8721-c8c27a1d3387

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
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
theorem solution (p q w : ℕ) (lam2 : Fin q → ℕ) (m : ℤ) (u : (rationalBlockModuleSetting p q w lam2).W) :
    ((m • u : (rationalBlockModuleSetting p q w lam2).W) : VQ p q w lam2) = m • (u : VQ p q w lam2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
