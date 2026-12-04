-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mk_dpow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:04:51.244171+00:00
-- url     : https://prove2.me/submissions/105655e8-ff01-4e1d-becb-3c15b1a50498

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_0d.hex_6c.Thm_GroundTheory_PAdicHodge_ACris_dpow_mul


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
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ RingHom.ker (fontaineTheta (normInteger K) p))
    {m n : ℕ} (h : m ≤ n) :
    Ideal.Quotient.mk (kerAway K p ^ m) (dpow n x) = 0 := by
  rw [mk_eq_zero_iff]
  rw [ker_eq_span_xiGen] at hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨dpow n c * algebraMap (AInf K p) _ (xiGen K p) ^ (n - m), ?_⟩
  have hpow : algebraMap (AInf K p) (Localization.Away (p : AInf K p)) (xiGen K p) ^ n =
      algebraMap (AInf K p) _ (xiGen K p) ^ m * algebraMap (AInf K p) _ (xiGen K p) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [dpow_mul, map_pow, hpow]
  ring
end GroundTheory.PAdicHodge.ACris
