-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.invOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:26:54.124176+00:00
-- url     : https://prove2.me/submissions/8a607720-3012-437b-bbfd-97ed7bc3e573

import Definitions.hex_18.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymmetricFiltrationIffSupported
import Definitions.hex_21.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_MapDomainInlInr
import Definitions.hex_f3.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_TransvectionInv
import Definitions.hex_ff.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_InvOp
import Theorems.hex_3e.hex_b2.Thm_PositivityTheory_Rg_Sw_LC_B3_invOp_of
import Theorems.hex_b1.hex_af.Thm_PositivityTheory_Rg_Sw_LC_PolynomialDifferentialOperators_compSt
import Theorems.hex_4f.hex_78.Thm_PositivityTheory_Rg_Sw_LC_PolynomialWeightAction_fftSym
import Theorems.hex_3f.hex_ae.Thm_PositivityTheory_Rg_Sw_LC_compSt
import Theorems.hex_98.hex_bc.Thm_PositivityTheory_Rg_Sw_LC_fftSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution : InvOp := B3.invOp_of compSt fftSym
end PositivityTheory.Rg.Sw.LC
