-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.smulU_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:33.241638+00:00
-- url     : https://prove2.me/submissions/b6b88b4f-ca0c-40aa-bc18-0f4e2edd3966

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_bc.hex_b5.Thm_Formalism_L2_Th1_H_Inh_smul_isom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (m : Type) [Fintype m] [DecidableEq m] :
    IsIsom (stdH L7 m) (stdH L7 m) (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) :=
  fun x y => smul_isom L7 m uu uu_norm x y
end Formalism.L2.Th1.H.Inh
