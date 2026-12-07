-- Prove2me | solution 1 for GlobalTheory.RamLine.mem_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:44:53.743759+00:00
-- url     : https://prove2.me/submissions/f39a1170-1171-4f51-bb00-bc38cf668be6

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_RamLine_sec_mem
import Theorems.hex_4a.hex_0f.Thm_GlobalTheory_RamLine_e_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : SplitPt D k)
variable {p} {N : ℕ}
namespace GlobalTheory.RamLine
theorem _root_.solution {y : AE D} (h1 : cA D y * y = 1) (h2 : (p.e + cA D p.e) * (y - 1) = y - 1)
    (h3 : valuation k (p.pr y) = 1) : y ∈ intRing D := by
  have h4 : p.pr (cA D y) * p.pr y = 1 := by rw [← map_mul, h1, map_one]
  have h5 : valuation k (p.pr (cA D y)) = 1 := by
    have := congrArg (valuation k) h4
    rwa [map_mul, h3, mul_one, map_one] at this
  have h6 : y = 1 - (p.e + cA D p.e) + p.sec (p.pr y) + cA D (p.sec (p.pr (cA D y))) := by
    rw [p.sec_pr, p.sec_pr, map_mul, cA_cA']
    linear_combination -h2
  rw [h6]
  exact add_mem (add_mem (sub_mem (one_mem _) (add_mem e_mem (cA_mem e_mem))) (sec_mem h3.le))
    (cA_mem (sec_mem h5.le))
end GlobalTheory.RamLine
