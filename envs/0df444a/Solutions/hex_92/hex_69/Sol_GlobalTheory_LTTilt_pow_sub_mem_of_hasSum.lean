-- Prove2me | solution 1 for GlobalTheory.LTTilt.pow_sub_mem_of_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:50.259872+00:00
-- url     : https://prove2.me/submissions/c6274398-6387-4e36-8631-c4f82a48ed0f

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_ed.hex_32.Thm_GlobalTheory_LTTilt_norm_le_of_hasSum
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (q : ℕ) (π : OC l) (F : PowerSeries (OC l))
    (hF : ∀ i, PowerSeries.coeff i (F - PowerSeries.X ^ q) ∈ span {π}) (x y : OC l)
    (hS : HasSum (fun i => ((PowerSeries.coeff i F * x ^ i : OC l) : ℂ_[l])) (y : ℂ_[l])) :
    x ^ q - y ∈ span {π} := by
  rw [mem_span_iff_norm]
  have h2 : HasSum (fun i => ((PowerSeries.coeff i (F - PowerSeries.X ^ q) * x ^ i : OC l) : ℂ_[l]))
      ((y : ℂ_[l]) - (x : ℂ_[l]) ^ q) := by
    have := hS.sub (hasSum_ite_eq q ((x : ℂ_[l]) ^ q))
    have e : (fun i => ((PowerSeries.coeff i (F - PowerSeries.X ^ q) * x ^ i : OC l) : ℂ_[l])) =
        fun i => ((PowerSeries.coeff i F * x ^ i : OC l) : ℂ_[l]) - (if i = q then (x : ℂ_[l]) ^ q else 0) := by
      funext i
      rw [map_sub, PowerSeries.coeff_X_pow]
      split_ifs with hi
      · subst hi
        push_cast
        ring
      · push_cast
        ring
    rw [e]
    exact this
  have h3 := norm_le_of_hasSum h2 (C := ‖(π : ℂ_[l])‖) fun i =>
    (mem_span_iff_norm _ _).1 (Ideal.mul_mem_right (x ^ i) _ (hF i))
  push_cast
  rw [norm_sub_rev]
  exact h3
end GlobalTheory.LTTilt
