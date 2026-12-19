-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:11:46.179455+00:00
-- url     : https://prove2.me/submissions/1936f364-3cfe-48a5-a1c9-81120e7ffc74

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_15.hex_96.Thm_GroundTheory_PAdicHodge_WAFrac_isUnit_of_eq_mul_of_ptRad_eq
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_4d.hex_9d.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_toAnn
import Theorems.hex_50.hex_4b.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {P Q : (𝓣).Pt} (hQ : (𝓣).ptRad Q.1 ∈ Set.Icc (σ0 : ℝ) ρ0)
    (hr : (𝓣).ptRad P.1 = (𝓣).ptRad Q.1) (hPQ : ¬ ∃ u : (𝓣).int, IsUnit u ∧ P.1 = u * Q.1) :
    (𝓣).annEval Q.2 hQ ((𝓣).ξAnn (ρ0 := ρ0) (σ0 := σ0) P.1) ≠ 0 := by
  intro h0
  rw [ξAnn_eq_toAnn, annEval_toAnn, (𝓣).ptEval_ξExt_eq Q hQ.2, (𝓣).toUntiltField_eq_zero_iff] at h0
  obtain ⟨B, hB, hPB⟩ := ((𝓣).toUntilt_eq_zero_iff (ξ := Q.1)).1 h0
  have hPB' : P.1 = Q.1 * ⟨B, hB⟩ := Subtype.ext hPB
  exact hPQ ⟨⟨B, hB⟩, isUnit_of_eq_mul_of_ptRad_eq hPB' hr, by rw [hPB', mul_comm]⟩
end GroundTheory.PAdicHodge.WAFrac
