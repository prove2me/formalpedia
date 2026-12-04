-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Df_toCx___apply_75ebe50ec32f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:36:57.974609+00:00
-- url     : https://prove2.me/submissions/1275e2f8-334e-44f7-8edc-ced3475c0e22

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
namespace GlobalTheory.Mem.Df
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hX : B.fields.Ok) (a : I.ι) (x : (MtHL I hX a).V) :
    toCxₛₗ I hX a x = toCx I hX a x := rfl
end GlobalTheory.Mem.Df
