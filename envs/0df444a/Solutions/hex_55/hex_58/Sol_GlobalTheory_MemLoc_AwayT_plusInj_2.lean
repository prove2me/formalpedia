-- Prove2me | solution 2 for GlobalTheory.MemLoc.AwayT.plusInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:48:11.778525+00:00
-- url     : https://prove2.me/submissions/431ea578-d681-4cdd-a55c-5c1d78cbedc1

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_26.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisEqAcrisLocalizationPeriodTStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Theorems.hex_b2.hex_bf.Thm_GlobalTheory_MemLoc_AwayT_lift_injective
import Theorems.hex_38.hex_88.Thm_GlobalTheory_MemLoc_Core_jP_alg
import Theorems.hex_79.hex_ac.Thm_GlobalTheory_MemLoc_crisP_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.AwayT
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.AwayT
theorem _root_.solution (C : Core l) : C.PlusInj :=
  lift_injective ((l : ℕ) : Per.Acris l) C.j C.jP C.jP_alg (crisP_injective l C.j C.j_cris)
end GlobalTheory.MemLoc.AwayT
