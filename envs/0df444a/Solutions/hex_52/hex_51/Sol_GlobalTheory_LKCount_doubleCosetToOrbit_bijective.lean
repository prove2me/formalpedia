-- Prove2me | solution 1 for GlobalTheory.LKCount.doubleCosetToOrbit_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:41.329613+00:00
-- url     : https://prove2.me/submissions/9b03abae-8964-4c24-a548-92fe85defc14

import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Theorems.hex_b7.hex_70.Thm_GlobalTheory_LKCount_doubleCosetToOrbit_mk
import Theorems.hex_32.hex_9c.Thm_GlobalTheory_LKCount_LeftCosets_mk_eq_mk
import Theorems.hex_72.hex_0a.Thm_GlobalTheory_LKCount_LeftCosets_mk_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
open GlobalTheory GlobalTheory.LKCount
variable {Γ G : Type} [Group Γ] [Group G]
namespace GlobalTheory.LKCount
theorem _root_.solution (ι : Γ →* G) (H : Subgroup Γ) (K : Subgroup G) :
    Function.Bijective (doubleCosetToOrbit ι H K) := by
  constructor
  · intro p q hpq
    rw [← DoubleCoset.out_eq' _ _ p, ← DoubleCoset.out_eq' _ _ q] at hpq ⊢
    rw [doubleCosetToOrbit_mk, doubleCosetToOrbit_mk] at hpq
    obtain ⟨h, hh⟩ := Quotient.exact hpq
    have hh' : LeftCosets.mk ι K (ι (h : Γ) * q.out) = LeftCosets.mk ι K p.out := hh
    rw [LeftCosets.mk_eq_mk] at hh'
    refine ((DoubleCoset.eq _ _ _ _).2 ⟨ι h, Subgroup.mem_map_of_mem ι h.2, _, hh', ?_⟩).symm
    group
  · intro o
    induction o using Quotient.inductionOn with
    | h y =>
      refine ⟨DoubleCoset.mk _ _ (LeftCosets.rep ι K y), ?_⟩
      rw [doubleCosetToOrbit_mk, LeftCosets.mk_rep]
end GlobalTheory.LKCount
