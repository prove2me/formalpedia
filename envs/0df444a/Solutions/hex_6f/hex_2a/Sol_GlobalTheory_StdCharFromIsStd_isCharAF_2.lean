-- Prove2me | solution 2 for GlobalTheory.StdCharFromIsStd.isCharAF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:24:13.49864+00:00
-- url     : https://prove2.me/submissions/11a69806-7c0f-4081-8273-7f1a98b372b8

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_StdCharFromIsStd_norm_psi
import Theorems.hex_c3.hex_b8.Thm_GlobalTheory_StdCharFromIsStd_exists_ne_one
import Theorems.hex_a1.hex_d7.Thm_Formalism_FrobeniusOrbits_SplitK_exists_ne_one
import Theorems.hex_0e.hex_cd.Thm_GlobalTheory_SplitWeil_HasConductor_exists_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdCharFromIsStd
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.StdCharFromIsStd
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ) : IsCharAF F ψ :=
  ⟨hψ.1, norm_psi hψ, hψ.2.1, exists_ne_one hψ⟩
end GlobalTheory.StdCharFromIsStd
