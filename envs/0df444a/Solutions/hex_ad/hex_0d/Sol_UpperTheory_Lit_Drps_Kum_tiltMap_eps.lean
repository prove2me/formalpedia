-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.tiltMap_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:13.022112+00:00
-- url     : https://prove2.me/submissions/ea3a75b5-35ea-4252-b712-472ab77f7aad

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_1d.hex_a6.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_coeff_ofCompatible
import Theorems.hex_c1.hex_f0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_preTilt_ext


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
namespace UpperTheory.Lit.Drps.Kum
theorem _root_.solution : Formalism.Per6.tiltMap l AI.ε = epsT AI :=
  IsPerfectoidField.preTilt_ext l fun n => by
    rw [epsT, IsPerfectoidField.coeff_ofCompatible, Formalism.Per6.tiltMap]
    show (Formalism.Per6.modPEquiv l) (PreTilt.coeff n AI.ε) = _
    rw [AI.ε_coeff]
    rfl
end UpperTheory.Lit.Drps.Kum
