-- Prove2me | solution 1 for LateralTheory.KummerTheory.KerPf.smul_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:48.774936+00:00
-- url     : https://prove2.me/submissions/3a2269a9-79d3-4c8a-883b-ce8899af8a17

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
universe u
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.KerPf
variable (l : ℕ) [Fact l.Prime]
omit [Fact l.Prime]
namespace LateralTheory.KummerTheory.KerPf
theorem _root_.solution (E : Spc) (n i : ℤ) (k b : ℕ) (hkb : k ≤ b) (z : Ht (l ^ k) E n i) : (l ^ b) • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ k)), (CharP.cast_eq_zero_iff (ZMod (l ^ k)) (l ^ k) _).2 (pow_dvd_pow l hkb), zero_smul]
end LateralTheory.KummerTheory.KerPf
