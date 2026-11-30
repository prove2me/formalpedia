-- Prove2me | solution 1 for Formalism.L2.Th1.H.TripleEighth_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:21.628165+00:00
-- url     : https://prove2.me/submissions/6307a322-f56b-499e-bc90-8c26a1e55f33

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Th1_H_TripleConj_proof
import Theorems.hex_8d.hex_8e.Thm_Formalism_L2_Th1_H_TripleEighth_of
import Theorems.hex_82.hex_21.Thm_Formalism_L2_Th1_H_TripleFormula_proof
import Theorems.hex_cd.hex_a8.Thm_Formalism_L2_Th1_H_TripleSumEighth_of
import Theorems.hex_ae.hex_d8.Thm_Formalism_L2_Th1_H_degenerateGaussSum
import Theorems.hex_4c.hex_99.Thm_Formalism_L2_Th1_H_triplePhaseQuadratic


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Tri
namespace Formalism.L2.Th1.H
theorem _root_.solution : TripleEighth :=
  TripleEighth_of TripleFormula_proof (TripleSumEighth_of triplePhaseQuadratic degenerateGaussSum)
    TripleConj_proof
end Formalism.L2.Th1.H
