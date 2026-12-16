-- Prove2me | solution 2 for GlobalTheory.HoweLocal.dTr_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:49:17.529486+00:00
-- url     : https://prove2.me/submissions/9c064962-873b-4521-bb7e-d4811ee5c54c

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExistsMoved
import Definitions.hex_35.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftMatMapSelf
import Definitions.hex_ed.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocCoLocDarboux
import Definitions.hex_e0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocChrOfResEtaPow
import Definitions.hex_8f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtContNormNontriv
import Definitions.hex_05.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityForTransport
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnLocOpsNonsplit
import Definitions.hex_60.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftEMulEq
import Definitions.hex_87.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfActs
import Definitions.hex_7e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnLocOpsMemberNonsplit
import Definitions.hex_7a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDblLocal
import Definitions.hex_6a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityForClosure
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal
namespace GlobalTheory.HoweLocal
theorem _root_.solution {R E : Type} [CommRing R] [Invertible (2 : R)] [CommRing E] [Algebra R E] (c : E →ₐ[R] E) (ξ : E) {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (JA : Matrix α α E) (JB : Matrix β β E) {κ : Type} [Fintype κ]
    (co : Darboux (symp c ξ JA JB) κ) (y : Matrix β α E) : (dTr c ξ JA JB co).e y = co.e yᵀ := rfl
end GlobalTheory.HoweLocal
