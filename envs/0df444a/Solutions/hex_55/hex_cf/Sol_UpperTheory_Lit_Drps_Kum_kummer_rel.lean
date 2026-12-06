-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.kummer_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:41.946471+00:00
-- url     : https://prove2.me/submissions/db60650d-fd5f-4e59-b9b7-35a27623dccb

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_1f.hex_34.Thm_UpperTheory_Lit_Drps_Kum_tiltGal_lFlat
import Theorems.hex_23.hex_89.Thm_UpperTheory_Lit_Drps_Kum_epsPow_epsPow
import Theorems.hex_54.hex_ce.Thm_GroundTheory_PAdicHodge_epsPow_add
import Theorems.hex_70.hex_ae.Thm_GroundTheory_PAdicHodge_epsPow_injective
import Theorems.hex_ec.hex_85.Thm_GroundTheory_PAdicHodge_kummerEta_eq_epsPow
import Theorems.hex_42.hex_84.Thm_GroundTheory_PAdicHodge_tiltGal_epsPow
import Theorems.hex_0b.hex_d6.Thm_GroundTheory_PAdicHodge_tilt_mul_left_cancel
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
theorem _root_.solution {a b : ℤ_[l]} (ha : epsPow untilt_epsilon a = epsT AI) (hb : lFlat l = pFlat l * epsPow untilt_epsilon b)
    (g : Formalism.BasicNotions.Loc.GQ l) :
    kummerC untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one (Formalism.Per6.toBot g) +
      (cycloChar ⊥ (Formalism.Per6.toBot g) : ℤ_[l]) * b = b + a * GlobalTheory.Pst.kummer P g := by
  apply epsPow_injective untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one
  apply tilt_mul_left_cancel (pFlat_ne_zero (p := l))
  have h1 := tiltGal_lFlat AI g
  have hp : tiltGal (Formalism.Per6.toBot g) (pFlat l) = pFlat l * kummerEta (Formalism.Per6.toBot g) :=
    pFlat_mul_kummerEta (Formalism.Per6.toBot g)
  rw [hb, map_mul, hp, tiltGal_epsPow, epsPow_epsPow AI ha,
    kummerEta_eq_epsPow untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one, mul_assoc, mul_assoc,
    ← epsPow_add, ← epsPow_add] at h1
  exact h1
end UpperTheory.Lit.Drps.Kum
