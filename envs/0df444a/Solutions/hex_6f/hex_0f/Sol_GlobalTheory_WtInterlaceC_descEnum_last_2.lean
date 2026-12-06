-- Prove2me | solution 2 for GlobalTheory.WtInterlaceC.descEnum_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:48.731003+00:00
-- url     : https://prove2.me/submissions/60eda950-b26c-428b-bd59-8e0abbfa49e7

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_SignedHC_descEnum_mem
import Theorems.hex_97.hex_db.Thm_GlobalTheory_SignedHC_image_descEnum
import Theorems.hex_74.hex_60.Thm_GlobalTheory_SignedHC_strictAnti_descEnum
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
namespace GlobalTheory.WtInterlaceC
theorem _root_.solution {m : ℕ} {E : Finset ℚ} (h : E.card = m) (hm : 0 < m) {z : ℚ} (hz : z ∈ E)
    (hmin : ∀ y ∈ E, z ≤ y) : descEnum E h ⟨m - 1, by omega⟩ = z := by
  apply le_antisymm
  · rw [← image_descEnum E h] at hz
    obtain ⟨j, -, hj⟩ := mem_image.1 hz
    rw [← hj]
    exact (strictAnti_descEnum E h).antitone (Fin.mk_le_mk.2 (by have := j.2; omega))
  · exact hmin _ (descEnum_mem E h _)
end GlobalTheory.WtInterlaceC
