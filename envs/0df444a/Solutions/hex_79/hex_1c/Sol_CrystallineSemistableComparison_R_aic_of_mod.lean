-- Prove2me | solution 1 for CrystallineSemistableComparison.R.aic_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:16:56.251241+00:00
-- url     : https://prove2.me/submissions/d8894170-fe12-4e6e-902f-ef2b12b29718

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_4d.hex_f5.Thm_CrystallineSemistableComparison_R_mk_mem_jacobson
import Theorems.hex_f6.hex_06.Thm_CrystallineSemistableComparison_R_mem_jacobson_of_complete
import Theorems.hex_e2.hex_bc.Thm_CrystallineSemistableComparison_RL_aic_limit
import Theorems.hex_97.hex_45.Thm_CrystallineSemistableComparison_RL_dich_comp
import Theorems.hex_3e.hex_7d.Thm_CrystallineSemistableComparison_RL_pow_dvd
import Theorems.hex_98.hex_36.Thm_CrystallineSemistableComparison_RL_step_comp
import Theorems.hex_7c.hex_0f.Thm_CrystallineSemistableComparison_RL_step_glob
import Theorems.hex_46.hex_3d.Thm_CrystallineSemistableComparison_RL_surj_pass
import Theorems.hex_80.hex_b5.Thm_GlobalTheory_CompanionTheory_CompDich_dich_comp
import Theorems.hex_6f.hex_20.Thm_GlobalTheory_CompanionTheory_NewtonStep_step_comp
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
namespace CrystallineSemistableComparison.R
theorem _root_.solution (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S] (h0 : ϖ ∈ nonZeroDivisors S) (hv : Val ϖ)
    (h : Aic (S ⧸ Ideal.span {ϖ ^ 2})) : Aic S := by
  refine RL.aic_limit ϖ (RL.step_glob ϖ fun m hm => ?_) (RL.pow_dvd ϖ h0 hv)
  refine RL.step_comp _ (mk_mem_jacobson (mem_jacobson_of_complete ϖ) _) ((RL.dich_comp ϖ m hm.isPrime).2 h0)
    ((RL.dich_comp ϖ m hm.isPrime).1 hv) ((RL.surj_pass (Ideal.quotientMap _ (Ideal.Quotient.mk (compI m)) ?_) ?_).1 h)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
    exact Ideal.mem_span_singleton_self _
  · exact Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective
end CrystallineSemistableComparison.R
