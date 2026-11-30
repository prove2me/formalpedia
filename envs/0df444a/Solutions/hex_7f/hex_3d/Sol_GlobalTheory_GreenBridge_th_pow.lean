-- Prove2me | solution 1 for GlobalTheory.GreenBridge.th_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:46.044967+00:00
-- url     : https://prove2.me/submissions/ac0879a2-ea62-4860-bba7-9e3a427c2316

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_1d.hex_66.Thm_GlobalTheory_GreenBridge_th_uu
import Theorems.hex_70.hex_07.Thm_GlobalTheory_GreenBridge_th_ext
import Theorems.hex_df.hex_1f.Thm_GlobalTheory_GreenBridge_unit_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) (m : ℕ) :
    th L hd (x ^ m) = th L hd x ^ m := by
  refine th_ext L hd ?_
  rw [th_uu L hd (unit_pow hx m), MonoidHom.pow_apply, Units.val_pow_eq_pow_val, th_uu L hd hx, map_pow]
end GlobalTheory.GreenBridge
