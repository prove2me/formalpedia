-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_proof_730301ea002c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T05:54:20.926343+00:00
-- url     : https://prove2.me/submissions/e3068c23-fe64-4ed9-8d21-5bdb5a3200e2

import Mathlib
import Definitions.hex_e3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_ComapMaximalIdealParDVR
import Definitions.hex_ec.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsChowNorm
import Definitions.hex_68.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSecAlgField
import Theorems.hex_06.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_genPar_algebraicIndependent_e5b691f6d8b9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.Vertical
namespace SecAlgField
theorem _root_.solution (h₁ : SecAlgFinite.Statement) (h₂ : GenSecDomain.Statement) :
    SecAlgField.Statement := by
  intro k _ n e Q g hQ hg
  show IsField (GenSec k e Q)
  have : Module.Finite (GenParField k e n) (GenSec k e Q) :=
    h₁ k (GenParField k e n) n e Q g (genPar k e n)
      (SecAlgField.genPar_algebraicIndependent k e n) hQ hg
  have : IsDomain (GenSec k e Q) := h₂ k n e Q g hQ hg
  exact isField_of_isIntegral_of_isField' (R := GenParField k e n) (Field.toIsField _)
end SecAlgField
end GroundTheory.Heights₂.Heights.Vertical
