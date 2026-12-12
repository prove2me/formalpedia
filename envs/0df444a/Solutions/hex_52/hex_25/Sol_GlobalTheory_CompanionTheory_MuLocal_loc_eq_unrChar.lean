-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MuLocal.loc_eq_unrChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:21:38.375486+00:00
-- url     : https://prove2.me/submissions/28e55b0f-268a-41ef-9a20-a32e66f84ce9

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesSatakeParameters
import Definitions.hex_00.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNormalisedOfDualIsConj
import Definitions.hex_a8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitAtOfValuation
import Theorems.hex_f1.hex_05.Thm_GlobalTheory_CompanionTheory_MuLocal_isUnitAt_of_valuation
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_PrinSat_eq_unrChar_of_ord
import Theorems.hex_19.hex_24.Thm_GlobalTheory_PrinSat_ord_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuLocal
open Formalism.L2.Host GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MuLocal
theorem _root_.solution {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} (h : χ.UnrAt w) :
    χ.loc w = GlobalTheory.SmGL.unrChar (w.adicCompletion E) (χ.val w) :=
  GlobalTheory.PrinSat.eq_unrChar_of_ord (fun x hx => h x (isUnitAt_of_valuation w x hx)) (GlobalTheory.PrinSat.ord_unif w)
end GlobalTheory.CompanionTheory.MuLocal
