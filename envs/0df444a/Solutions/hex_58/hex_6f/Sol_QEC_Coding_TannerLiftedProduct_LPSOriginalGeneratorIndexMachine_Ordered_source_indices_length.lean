-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Ordered.source_indices_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T14:15:32.39166+00:00
-- url     : https://prove2.me/submissions/b9cdb7cc-3a21-432a-86c7-55003ec5481d

import Definitions.hex_73.hex_e2.Def_QEC_Coding_BitTuring_UnaryRetainedFieldComputation
import Definitions.hex_55.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLIndexMachine
import Definitions.hex_26.hex_90.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLLookupMachine
import Definitions.hex_a3.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSGeneratorMatrixListMachine
import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
import Definitions.hex_ae.hex_95.Def_QEC_Coding_ExpanderCodes_LPSOriginalGeneratorIndexMachine
import Theorems.hex_23.hex_60.Thm_QEC_Coding_TannerLiftedProduct_LPSGeneratorMatrixListMachine_sourceDirections_length


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Ordered
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Ordered._p2m_local_instance_8252a2e3b6_393
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Ordered
theorem _root_.solution {p:ℕ} (a:LPSResiduePrime p):
 (indices a (LPSGeneratorMatrixListMachine.sourceDirections a.degreePrime a.degreeModFour)).length=p+1:=by
 rw [indices_length,LPSGeneratorMatrixListMachine.sourceDirections_length]
end QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Ordered
