-- Prove2me | solution 1 for GlobalTheory.LKLoc.GLOneUnit.mem_twCent_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:19:32.584063+00:00
-- url     : https://prove2.me/submissions/10b01634-8032-453d-8217-7e07f4fe1df1

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact
import Theorems.hex_01.hex_7f.Thm_GlobalTheory_LKLoc_GLOneUnit_comm
import Theorems.hex_58.hex_83.Thm_GlobalTheory_LKLoc_GLOneUnit_sig_eq_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
namespace GlobalTheory.LKLoc.GLOneUnit
theorem _root_.solution (δ g : GL (Fin 1) (Kn p K r))
    (hg : (((g : Matrix (Fin 1) (Fin 1) (Kn p K r)) 0 0 : Kn p K r) : PadicAlgCl p) ∈ K) :
    g ∈ GlobalTheory.BCT.twCent (sig p K 1 r) δ := by
  show g * δ = δ * sig p K 1 r g
  rw [sig_eq_of_mem p K r g hg, comm]
end GlobalTheory.LKLoc.GLOneUnit
