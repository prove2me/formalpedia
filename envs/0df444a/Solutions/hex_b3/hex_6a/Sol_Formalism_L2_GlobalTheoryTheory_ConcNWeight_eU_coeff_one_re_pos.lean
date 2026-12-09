-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcNWeight.eU_coeff_one_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:46.507935+00:00
-- url     : https://prove2.me/submissions/f5770440-c9af-401b-95e7-18cf50f64068

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Theorems.hex_de.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_entN_one_ne
import Theorems.hex_48.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_eDat_coeff_one_re_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
namespace Formalism.L2.GlobalTheoryTheory.ConcNWeight
theorem _root_.solution (g N : ℕ) [NeZero g] (ψ₀ : AddChar (ZMod g) ℂ) :
    0 < ((eU g N ψ₀).coeff 1).re := by
  unfold eU
  refine eDat_coeff_one_re_pos g N _ _ ψ₀ ?_ ?_
  · intro a b
    exact ⟨fun hab => Matrix.one_apply_ne hab.ne', fun hab => by subst hab; exact Matrix.one_apply_eq a⟩
  · beta_reduce
    exact Finset.sum_eq_zero fun i _ => entN_one_ne (by omega)
end Formalism.L2.GlobalTheoryTheory.ConcNWeight
