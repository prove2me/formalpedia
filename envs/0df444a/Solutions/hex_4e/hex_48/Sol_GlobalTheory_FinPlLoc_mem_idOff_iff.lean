-- Prove2me | solution 1 for GlobalTheory.FinPlLoc.mem_idOff_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:01:59.721557+00:00
-- url     : https://prove2.me/submissions/72c417da-fb1c-4e6d-9b8d-f405cbb798a9

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
namespace GlobalTheory.FinPlLoc
theorem _root_.solution (P : Pl D → Prop) (a : AE D) : a ∈ idOff D P ↔ idem D P * a = 0 := by
  unfold idOff
  rw [Submodule.mem_iInf]
  constructor
  · intro ha
    apply eq_zero_of_comp
    · rw [map_mul]; unfold idem; rw [infPart_pair, zero_mul]
    · intro w
      rw [map_mul]
      by_cases hw : P w
      · rw [RingHom.mem_ker.1 (ha ⟨w, hw⟩), mul_zero]
      · rw [compAt_idem, if_neg hw, zero_mul]
  · intro h w
    apply RingHom.mem_ker.2
    have := congrArg (compAt D w.1) h
    rw [map_mul, compAt_idem, if_pos w.2, one_mul, map_zero] at this
    exact this
end GlobalTheory.FinPlLoc
