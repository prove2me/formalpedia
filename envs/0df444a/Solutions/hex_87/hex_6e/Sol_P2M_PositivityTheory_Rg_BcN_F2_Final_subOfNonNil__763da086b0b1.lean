-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcN_F2_Final_subOfNonNil__763da086b0b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:13.996486+00:00
-- url     : https://prove2.me/submissions/4316fdb9-eed2-492b-a769-0006e65f12ba

import Definitions.hex_5b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructureStatement
import Definitions.hex_38.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProductsStatement
import Mathlib
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_b2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsolateRepresentationAtCharacterStatement
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
import Definitions.hex_94.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotientsStatement
import Definitions.hex_4a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocFinal
import Theorems.hex_a4.hex_59.Thm_GlobalTheory_T_subquotient_of_non_nilpotent_variant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcN PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcN.F2.Final
open PositivityTheory.Rg.BcN.F2
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (ι : Type) [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.Rg.BcN.F2.Final
theorem _root_.solution : SubOfNonNil' F ι := GlobalTheory.T.subquotient_of_non_nilpotent_variant F ι
end PositivityTheory.Rg.BcN.F2.Final
