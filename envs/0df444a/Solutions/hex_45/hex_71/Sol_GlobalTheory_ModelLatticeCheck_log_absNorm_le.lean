-- Prove2me | solution 1 for GlobalTheory.ModelLatticeCheck.log_absNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:31.264819+00:00
-- url     : https://prove2.me/submissions/d5d41729-bd61-4143-9a3f-daab48b0f519

import Mathlib
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_85.hex_db.Thm_GlobalTheory_LatticeData_halfDifferent_ne_bot
import Theorems.hex_51.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_absNorm_bb_sq_le
import Theorems.hex_9e.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_finrank_E
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ModelLatticeCheck
namespace GlobalTheory.ModelLatticeCheck
theorem _root_.solution (D : D7) :
    Real.log (Ideal.absNorm D.host.𝔟 : ℕ) ≤ (fdeg D.host.E : ℝ) * Real.log (ReciprocityTheory.ChartRestriction.G.FD.rdE D.host.E) := by
  have hfr := ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.finrank_E D
  have hsq := ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.absNorm_bb_sq_le D
  have hN : 0 < Ideal.absNorm D.host.𝔟 :=
    Nat.pos_of_ne_zero fun e => GlobalTheory.LatticeData.halfDifferent_ne_bot D (Ideal.absNorm_eq_zero_iff.1 e)
  have hf0 : 0 < D.R.f := by
    have : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
    omega
  have hfd : fdeg D.host.E = D.R.f := by unfold fdeg; omega
  have hd : 0 < dE D.host.E := by
    unfold dE; exact abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero D.host.E)
  have hfR : (0 : ℝ) < D.R.f := by exact_mod_cast hf0
  have e : (fdeg D.host.E : ℝ) * Real.log (ReciprocityTheory.ChartRestriction.G.FD.rdE D.host.E) = Real.log (dE D.host.E) / 2 := by
    unfold ReciprocityTheory.ChartRestriction.G.FD.rdE
    rw [Real.log_rpow hd, hfd, hfr]
    push_cast
    field_simp
  have hle : ((Ideal.absNorm D.host.𝔟 : ℕ) : ℝ) ^ 2 ≤ dE D.host.E := by
    have : ((Ideal.absNorm D.host.𝔟 : ℕ) : ℝ) ^ 2 ≤ ((discr D.host.E).natAbs : ℝ) := by exact_mod_cast hsq
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    exact this
  have hNR : (0 : ℝ) < (Ideal.absNorm D.host.𝔟 : ℕ) := by exact_mod_cast hN
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at this
  rw [e]
  push_cast at this
  linarith
end GlobalTheory.ModelLatticeCheck
