-- Prove2me | solution 1 for GlobalTheory.SwapSchur.splitC_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:36.207418+00:00
-- url     : https://prove2.me/submissions/f85e67a7-0aa4-4e2d-8c91-f63c0cf07837

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_f5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapNegApply
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruh
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_47.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisSliceT
import Definitions.hex_ad.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtCoord
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentCharacterValue
import Definitions.hex_0a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceTransformSchwartzBijective
import Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestExtra
import Definitions.hex_f5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelLocalTriple
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SwapSchur
open GlobalTheory.SwapSlice
namespace GlobalTheory.SwapSchur
theorem _root_.solution {R : Type} [Add R] {m n : ℕ} (Y C : Matrix (Fin m) (Fin (n + n)) R) :
    splitC (Y + C) = splitC Y + splitC C := rfl
end GlobalTheory.SwapSchur
