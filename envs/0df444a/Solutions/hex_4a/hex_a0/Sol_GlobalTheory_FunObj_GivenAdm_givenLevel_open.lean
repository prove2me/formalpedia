-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.givenLevel_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:08.28527+00:00
-- url     : https://prove2.me/submissions/1cf7e4dd-12e0-438a-ba4b-cee8f88677b3

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_d1.hex_69.Thm_GlobalTheory_FunObj_GivenAdm_mem_glLatCong
import Theorems.hex_04.hex_67.Thm_GlobalTheory_FunObj_GivenAdm_isOpen_glLatCong
import Theorems.hex_f9.hex_d1.Thm_GlobalTheory_FunObj_GivenAdm_exists_types
import Theorems.hex_3a.hex_dd.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_succ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_14.hex_35.Thm_GlobalTheory_StepData_TypeDatum_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
variable (B : Frames G) (Φ : G.Datum)
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution (hL : L.Is μ₀) (hw : w ∈ locPl G t) (X : ℕ × ℕ) :
    IsOpen (givenLevel G t w X : Set (GL (Fin ((locGrid G t w).rank X)) (Kw w))) ∧ givenLevel G t w X ≤ KO (Kw w) _ := by
  obtain ⟨i, _ | j⟩ := X
  · rw [givenLevel]
    exact ⟨isOpen_glLatCong _, fun g hg => (mem_glLatCong.1 hg).1⟩
  · rcases i with _ | i
    · obtain ⟨P, hP, -⟩ := exists_types hL hw
      rw [givenLevel_succ (hP _)]
      exact ⟨TypeDatum.isOpen _, TypeDatum.le_KO _⟩
    · exact ⟨SplitFlip.isOpen_KO, le_rfl⟩
end GlobalTheory.FunObj.GivenAdm
