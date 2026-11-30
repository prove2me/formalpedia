-- Prove2me | solution 1 for Nikodym.LowerBound.ker_omittedJetsLinearMap_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:13.997633+00:00
-- url     : https://prove2.me/submissions/2002cfef-ddaa-41ec-b0b5-87cd7047aacf

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Theorems.hex_29.hex_df.Thm_Nikodym_LowerBound_sum_jetDim_compl_add_sum_jetDim
import Theorems.hex_d7.hex_c5.Thm_Nikodym_LowerBound_finrank_range_omittedJetsLinearMap_le
import Theorems.hex_b0.hex_d5.Thm_Nikodym_LowerBound_sum_jetDim_le_hilbert


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
omit [DecidableEq (Fin d → F)]
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlt : hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) <
      hilbert I T + ∑ b ∈ B₀, jetDim I (liftPt b) r) :
    LinearMap.ker (omittedJetsLinearMap I r B₀ T) ≠ ⊥ := by
  classical
  intro hker
  have h1 := LinearMap.finrank_range_add_finrank_ker (omittedJetsLinearMap I r B₀ T)
  have h2 := finrank_range_omittedJetsLinearMap_le I r B₀ T
  have h3 := sum_jetDim_compl_add_sum_jetDim I r B₀
  have h4 := sum_jetDim_le_hilbert I r (F := F)
  rw [hker, finrank_bot, add_zero] at h1
  change _ < Module.finrank K (restrictionSpace I T) + _ at hlt
  omega
end Nikodym.LowerBound
