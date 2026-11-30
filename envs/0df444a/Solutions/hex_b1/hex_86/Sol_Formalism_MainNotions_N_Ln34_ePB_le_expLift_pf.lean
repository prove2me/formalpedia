-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ePB_le_expLift_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:40.915503+00:00
-- url     : https://prove2.me/submissions/49738f4a-e177-4bcc-a955-beaff986d6f6

import Definitions.hex_3f.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfB
import Definitions.hex_e6.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPf
import Theorems.hex_29.hex_f3.Thm_P2M_Formalism_MainNotions_N_Ln34_padicValNat_le_of_dvd__af54760b5d4e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules Formalism.MainNotions.N.Ln34.CyclotomicLifting
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l M H h : ℕ) (jumps : Finset ℤ) (hM : M ≤ h) (hH : H ≤ 2 * h) :
    Formalism.MainNotions.LiftingTheory.ePB l 1 M H jumps ≤ expLift l h (Formalism.MainNotions.LiftingTheory.JSet jumps M) := by
  unfold Formalism.MainNotions.LiftingTheory.ePB expLift LiftingTheory.eWB LIFT.eU
  have h1 : padicValNat l (2 * H).factorial ≤ padicValNat l (2 * (2 * h)).factorial :=
    padicValNat_le_of_dvd' l (Nat.factorial_dvd_factorial (by omega)) (Nat.factorial_ne_zero _)
  have h2 : padicValNat l M.factorial ≤ padicValNat l h.factorial :=
    padicValNat_le_of_dvd' l (Nat.factorial_dvd_factorial hM) (Nat.factorial_ne_zero _)
  omega
end Formalism.MainNotions.N.Ln34
