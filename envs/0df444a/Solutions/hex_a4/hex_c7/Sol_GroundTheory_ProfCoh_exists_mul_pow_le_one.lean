-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_mul_pow_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:45.166434+00:00
-- url     : https://prove2.me/submissions/5f5d1b6d-16b9-47b4-958d-9a7d3d903fb4

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
namespace GroundTheory.ProfCoh
theorem _root_.solution {a b : WithZero (Multiplicative ℤ)} (ha0 : a ≠ 0) (ha : a < 1)
    (hb : b ≠ 0) : ∃ N : ℕ, b * a ^ N ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = WithZero.exp k := ⟨_, (WithZero.exp_log ha0).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, b = WithZero.exp m := ⟨_, (WithZero.exp_log hb).symm⟩
  have hk : k < 0 := by
    rw [← WithZero.exp_zero] at ha
    exact WithZero.exp_lt_exp.1 ha
  refine ⟨m.toNat, ?_⟩
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  have : (m.toNat : ℤ) * k ≤ -(m.toNat : ℤ) := by nlinarith [Int.self_le_toNat m]
  rw [nsmul_eq_mul]
  omega
end GroundTheory.ProfCoh
