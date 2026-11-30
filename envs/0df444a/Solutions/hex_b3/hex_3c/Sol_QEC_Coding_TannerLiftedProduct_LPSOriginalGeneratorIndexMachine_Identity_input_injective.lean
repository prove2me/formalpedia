-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Identity.input_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T10:55:39.87218+00:00
-- url     : https://prove2.me/submissions/a95ddb26-02f7-4272-9d1a-f01fe25d2bdc

import Definitions.hex_73.hex_e2.Def_QEC_Coding_BitTuring_UnaryRetainedFieldComputation
import Definitions.hex_55.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLIndexMachine
import Definitions.hex_26.hex_90.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLLookupMachine
import Definitions.hex_a3.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSGeneratorMatrixListMachine
import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
import Definitions.hex_ae.hex_95.Def_QEC_Coding_ExpanderCodes_LPSOriginalGeneratorIndexMachine
import Theorems.hex_e1.hex_3f.Thm_QEC_Coding_BitTuring_UnaryArithmetic_unary_injective


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Identity
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open LPSPSLSearchMachine
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Identity._p2m_local_instance_8252a2e3b6_304
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Identity
theorem _root_.solution:Function.Injective (fun a:Input=>unary a.val):=by
 intro a b h
 apply Subtype.ext
 exact unary_injective h
end QEC.Coding.TannerLiftedProduct.LPSOriginalGeneratorIndexMachine.Identity
