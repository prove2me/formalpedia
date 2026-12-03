-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_proof_6f31f8109dd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:51:16.407312+00:00
-- url     : https://prove2.me/submissions/8f46503b-4a34-4529-a8f4-931f5fccc2bf

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
import Definitions.hex_32.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsTer
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_81.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_UnitaryCovolumeLowerBound
import Theorems.hex_b5.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0
import Theorems.hex_31.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_one_le_rootDiscr_3c73565e152b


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryCovolumeLowerBound
theorem _root_.solution (hE : UnitaryCovolume.Statement) (hM : UnitaryMinkowskiBound.Statement) (hR : UnitaryIsotropicRank.Statement)
    (hP : UnitaryFirstMinimumPositive.Statement) : UnitaryCovolumeLowerBound.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ Em _ _ _ D z hz
  have hlam := hP D z hz
  have hrd := UnitaryCovolumeLowerBound.one_le_rootDiscr Em
  have hcast : ((Fintype.card Ψ * (D.N - D.j) : ℕ) : ℝ) = (D.f * D.j' : ℝ) := by
    push_cast
    rfl
  rw [hcast, ← one_div]
  have hrhs : 0 ≤ (D.f * D.j' : ℝ) *
      (2 * Real.posLog (1 / D.lam1 z) + Real.log (2 * (D.f * D.j' : ℝ) * rootDiscr Em)) := by
    rcases Nat.eq_zero_or_pos (D.f * D.j') with h0 | h0
    · have : (D.f * D.j' : ℝ) = 0 := by exact_mod_cast h0
      rw [this, zero_mul]
    · have h1 : (1 : ℝ) ≤ D.f * D.j' := by exact_mod_cast h0
      have : (1 : ℝ) ≤ 2 * (D.f * D.j' : ℝ) * rootDiscr Em := by
        have h2 : (1 : ℝ) ≤ 2 * (D.f * D.j' : ℝ) := by linarith
        exact one_le_mul_of_one_le_of_one_le h2 hrd
      have := Real.log_nonneg this
      have := Real.posLog_nonneg (x := 1 / D.lam1 z)
      positivity
  unfold FullerData.cuspU
  refine max_le hrhs (Real.iSup_le (fun s => ?_) hrhs)
  by_cases h : ∃ ρ v, IsNzFamily (D.torLat s) ρ v
  · obtain ⟨ρ, v, hv⟩ := h
    rw [← mul_assoc 2]
    exact UnitaryCovolumeLowerBound.neg_log_le hlam hrd hv.1 (hR D.herm (D.torLat s) (D.torLat_iso s) ρ v hv)
      (hE D z hz (D.torLat s) (D.torLat_le s) (D.torLat_iso s) (D.torLat_sat s) ρ v hv)
      (hM D z hz (D.torLat s) (D.torLat_le s) ρ v hv)
  · have : D.nz z (D.torLat s) = 1 := by
      unfold FullerData.nz HermDatum.nz
      rw [dif_neg h]
    rw [this, Real.log_one, neg_zero]
    exact hrhs
end UnitaryCovolumeLowerBound
end GroundTheory.Heights₂.Heights.NineStatements
