-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.derivation_of_lattice_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:00:27.626467+00:00
-- url     : https://prove2.me/submissions/498f02b8-eb78-4c4b-a590-a38fcc5f0581

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_c1.hex_f5.Thm_Formalism_MainNotions_G_Joints_geQ_vK_pow_mul
import Theorems.hex_be.hex_aa.Thm_Formalism_MainNotions_G_Joints_derivation_of_valuation_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D) : Formalism.MainNotions.PlaneGramData.adm6 D :=
  derivation_of_valuation_bound D h fun _ _ _ _ _ S c o => geQ_vK_pow_mul S c o
end Formalism.MainNotions.G.Joints
