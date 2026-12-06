-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.exists_lFlat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:41.258237+00:00
-- url     : https://prove2.me/submissions/f551369a-bf07-4ae9-8b7c-a6532e663b4e

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_fd.hex_e4.Thm_UpperTheory_Lit_Drps_Kum_coe_untilt_mul
import Theorems.hex_74.hex_d4.Thm_UpperTheory_Lit_Drps_Kum_untilt_lFlat
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps UpperTheory.Lit.Drps.Kum
variable {l : ℕ} [Fact l.Prime]
local notation "𝒪" => normInteger ℂ_[l]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[l]) l
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
variable {P : Formalism.BasicNotions.LocPrime l} (AI : Formalism.BasicNotions.LocAinf l P)
local notation "ε₀" => epsilon l
namespace UpperTheory.Lit.Drps.Kum
theorem _root_.solution : ∃ b : ℤ_[l], lFlat l = pFlat l * epsPow untilt_epsilon b := by
  obtain ⟨η, hη⟩ : pFlat l ∣ lFlat l :=
    preTilt_dvd_iff_norm_le.2 (le_of_eq (by rw [preTilt_norm_def, preTilt_norm_def, untilt_lFlat, coe_untilt_pFlat]))
  have hη1 : PreTilt.untilt η = 1 := by
    have h := congrArg (fun y => ((PreTilt.untilt y : 𝒪) : ℂ_[l])) hη
    rw [coe_untilt_mul, untilt_lFlat, coe_untilt_pFlat] at h
    apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact ((mul_eq_left₀ natCast_p_ne_zero_cp).1 h.symm)
  obtain ⟨b, hb⟩ := exists_epsPow_eq untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one hη1
  exact ⟨b, by rw [hη, hb]⟩
end UpperTheory.Lit.Drps.Kum
