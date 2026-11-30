-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.mem_unit_of_pow_mem_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:35.164721+00:00
-- url     : https://prove2.me/submissions/fa62f140-41be-4c75-b296-899984131d12

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
namespace GroundTheory.Global.KummerIndex
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 K))} (hp : p ≠ 0) {b : Kˣ}
    (hb : b ^ p ∈ S.unit K) : b ∈ S.unit K := by
  intro v hv
  have he : v.valuationOfNeZero (b ^ p) = 1 := by
    have h := hb v hv
    rw [← valuationOfNeZero_eq] at h
    exact_mod_cast h
  rw [map_pow] at he
  rw [← valuationOfNeZero_eq, (pow_eq_one_iff.1 he).resolve_right hp, WithZero.coe_one]
end GroundTheory.Global.KummerIndex
