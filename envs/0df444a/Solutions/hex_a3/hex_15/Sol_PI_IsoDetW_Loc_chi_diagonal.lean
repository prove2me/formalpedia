-- Prove2me | solution 1 for PI.IsoDetW.Loc.chi_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:31.370395+00:00
-- url     : https://prove2.me/submissions/edaf9183-1897-4f95-aac3-616f34700d14

import Mathlib
import Definitions.hex_24.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalLat
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Theorems.hex_34.hex_a6.Thm_PI_IsoDetW_Loc_std_eq
import Theorems.hex_57.hex_59.Thm_PI_IsoDetW_Loc_std_map_diagonal
import Theorems.hex_4d.hex_49.Thm_PI_IsoDetW_Loc_count_spanSingleton_prod
import Theorems.hex_5f.hex_e9.Thm_PI_IsoDetW_Loc_lidx_pi_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
namespace PI.IsoDetW.Loc
theorem _root_.solution (P : HeightOneSpectrum R) (D : ι → K) (hD : ∀ i, D i ≠ 0) :
    chi R P (Matrix.diagonal D) =
      FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors R) (∏ i, D i)) := by
  rw [chi, std_map_diagonal, std_eq, lidx_pi_frac P (fun _ => 1)
    (fun i => FractionalIdeal.spanSingleton _ (D i)) (fun _ => one_ne_zero)
    (fun i => FractionalIdeal.spanSingleton_ne_zero_iff.mpr (hD i)), count_spanSingleton_prod P D hD]
  simp [FractionalIdeal.count_one]
end PI.IsoDetW.Loc
