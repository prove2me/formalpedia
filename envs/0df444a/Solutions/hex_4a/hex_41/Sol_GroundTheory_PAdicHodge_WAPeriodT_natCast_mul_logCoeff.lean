-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.natCast_mul_logCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:05:08.692998+00:00
-- url     : https://prove2.me/submissions/75b03ba2-9323-4ead-aa38-6d004b0caae9

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_69.hex_c3.Thm_GroundTheory_PAdicHodge_WAPeriodT_natCast_mul_unitInv
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one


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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) : (n : 𝔸) * logCoeff p n = (-1) ^ (n + 1) := by
  set X := algebraMap (AInf ℂ_[p] p) 𝔸
    (IsPerfectoidField.padicIntToWitt p ((n / p ^ n.factorization p : ℕ) : ℤ_[p])) with hX
  set Y := algebraMap (AInf ℂ_[p] p) 𝔸 (IsPerfectoidField.padicIntToWitt p (unitInv p n)) with hY
  set P := algebraMap (AInf ℂ_[p] p) 𝔸 (p : AInf ℂ_[p] p) with hP
  set I := IsLocalization.Away.invSelf (S := 𝔸) (p : AInf ℂ_[p] p) with hI
  have e1 : (n : 𝔸) = P ^ n.factorization p * X := by
    rw [hP, hX, map_natCast, map_natCast, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.ordProj_mul_ordCompl_eq_self]
  have e2 : X * Y = 1 := by
    rw [hX, hY, ← map_mul, ← map_mul, natCast_mul_unitInv hn, map_one, map_one]
  have e3 : P ^ n.factorization p * I ^ n.factorization p = 1 := by
    rw [← mul_pow, hP, hI, IsLocalization.Away.mul_invSelf (S := 𝔸) (p : AInf ℂ_[p] p), one_pow]
  rw [e1, logCoeff, ← hY, ← hI]
  linear_combination (-1 : 𝔸) ^ (n + 1) * (X * Y) * e3 + (-1 : 𝔸) ^ (n + 1) * e2
end GroundTheory.PAdicHodge.WAPeriodT
