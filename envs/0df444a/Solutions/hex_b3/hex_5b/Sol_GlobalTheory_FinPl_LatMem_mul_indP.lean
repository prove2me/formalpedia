-- Prove2me | solution 1 for GlobalTheory.FinPl.LatMem.mul_indP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:19:08.627366+00:00
-- url     : https://prove2.me/submissions/27f76733-fa8d-4f22-92d9-6566d27608bc

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Theorems.hex_35.hex_d5.Thm_GlobalTheory_FinPl_LatMem_evalV_indP
import Theorems.hex_aa.hex_52.Thm_GlobalTheory_FinPl_LatMem_compFin_eq_compAt
import Theorems.hex_11.hex_7f.Thm_GlobalTheory_FinPl_LatMem_compInf_eq_zero
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}
namespace GlobalTheory.FinPl.LatMem
theorem _root_.solution {P : Pl D → Prop} {a : AE D} (ha : a ∈ idAt D P) :
    a * (pairA D.host.F 0 (indP D.host.F P) ⊗ₜ[D.host.F] (1 : D.host.E)) = a := by
  classical
  obtain ⟨h0, hw⟩ := mem_idAt_iff.1 ha
  refine GlobalTheory.AdelicU.Supp.adTens_ext (fun w => ?_) fun v => ?_
  · rw [map_mul, compInf_eq_zero h0, zero_mul]
  · rw [map_mul]
    have he : GlobalTheory.AdelicU.compFin D.host.F D.host.E v (pairA D.host.F 0 (indP D.host.F P) ⊗ₜ[D.host.F] (1 : D.host.E)) =
        evalV D.host.F v (indP D.host.F P) ⊗ₜ[D.host.F] (1 : D.host.E) := rfl
    by_cases hv : P v
    · rw [he, evalV_indP, if_pos hv]
      exact mul_one _
    · rw [compFin_eq_compAt, hw v hv, zero_mul]
end GlobalTheory.FinPl.LatMem
