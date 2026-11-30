-- Prove2me | solution 1 for GlobalTheory.LoopC.CovTerm.num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:31:59.900137+00:00
-- url     : https://prove2.me/submissions/fc384170-5603-4555-b54a-97e08592f80c

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
namespace GlobalTheory.LoopC.CovTerm
theorem _root_.solution (b rd ρ d P S NI : ℝ) (N f r c n : ℕ) (hb : 2 ≤ b) (hN : N = r + 1) (hr : 1 ≤ r)
    (hn : n = c + 20) (hrd0 : 0 ≤ rd) (hrd : rd ≤ b) (hd0 : 0 ≤ d) (hd : d ≤ b ^ f) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ b ^ (2 * N)) (hNI0 : 0 ≤ NI) (hNI : NI ≤ (b ^ ((1 + 4 * c) * N)) ^ (4 * f) * P ^ 10)
    (hP0 : 0 ≤ P) (hP : P ≤ (b ^ ((2 + 4 * n) * N ^ 2)) ^ (N * f) * S) (hS : 1 ≤ S) :
    (d * (4 * (N : ℝ) ^ 2) ^ f * ((4 ^ N * (N.factorial : ℝ) ^ 2 * ρ ^ (2 * N)) ^ f * P ^ 2) ^ 4 * NI *
        (N.factorial : ℝ) ^ (2 * f)) ^ (N ^ 2) * rd ^ (2 * f * N ^ 3) ≤
      ((b ^ (n * (2 * N) ^ 2 * f)) ^ (n * (2 * N)) * S ^ 4) ^ (n * r ^ 2) := by
  have hb1 : 1 ≤ b := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h1 : (N : ℝ) ≤ b ^ N := by
    calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
      _ ≤ b ^ N := by gcongr
  have h4 : (4 : ℝ) ≤ b ^ 2 := by nlinarith
  have h2 : (N.factorial : ℝ) ≤ (b ^ N) ^ N := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast N.factorial_le_pow
      _ ≤ _ := by gcongr
  have hNI' : NI ≤ (b ^ ((1 + 4 * c) * N)) ^ (4 * f) * ((b ^ ((2 + 4 * n) * N ^ 2)) ^ (N * f) * S) ^ 10 :=
    hNI.trans (by gcongr)
  calc _ ≤ (b ^ f * (b ^ 2 * (b ^ N) ^ 2) ^ f * (((b ^ 2) ^ N * ((b ^ N) ^ N) ^ 2 * (b ^ (2 * N)) ^ (2 * N)) ^ f *
        ((b ^ ((2 + 4 * n) * N ^ 2)) ^ (N * f) * S) ^ 2) ^ 4 *
        ((b ^ ((1 + 4 * c) * N)) ^ (4 * f) * ((b ^ ((2 + 4 * n) * N ^ 2)) ^ (N * f) * S) ^ 10) *
        ((b ^ N) ^ N) ^ (2 * f)) ^ (N ^ 2) * b ^ (2 * f * N ^ 3) := by gcongr
    _ = b ^ (N ^ 2 * f * (3 + (14 + 16 * c) * N + 26 * N ^ 2 + (36 + 72 * n) * N ^ 3) + 2 * f * N ^ 3) *
        S ^ (18 * N ^ 2) := by ring
    _ ≤ b ^ (8 * n ^ 3 * (r ^ 2 * f * N ^ 3)) * S ^ (4 * n * r ^ 2) := by
      have hN2 : N ^ 2 ≤ 4 * r ^ 2 := by subst hN; nlinarith
      have hN1 : 1 ≤ N := by omega
      have a0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
      have a1 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) _
      have a2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
      have a3 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
      have hn' : 20 ≤ n := by omega
      refine mul_le_mul (pow_le_pow_right₀ hb1 ?_) (pow_le_pow_right₀ hS ?_) (by positivity) (by positivity)
      · calc _ ≤ 4 * r ^ 2 * f * (3 * N ^ 3 + (14 + 16 * n) * N ^ 3 + 26 * N ^ 3 + (36 + 72 * n) * N ^ 3) +
              2 * (r ^ 2 * f) * N ^ 3 := by
              gcongr
              · omega
              · omega
              · exact Nat.le_mul_of_pos_left _ a3
          _ = (318 + 352 * n) * (r ^ 2 * f * N ^ 3) := by ring
          _ ≤ _ := by
              refine Nat.mul_le_mul_right _ ?_
              have : 400 * n ≤ n ^ 3 := by
                have : 400 ≤ n ^ 2 := by nlinarith
                calc 400 * n ≤ n ^ 2 * n := by gcongr
                  _ = n ^ 3 := by ring
              omega
      · nlinarith
    _ = _ := by ring
end GlobalTheory.LoopC.CovTerm
