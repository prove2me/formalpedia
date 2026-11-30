-- Prove2me | solution 1 for GlobalTheory.GreenBridge.regular_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:28:15.888014+00:00
-- url     : https://prove2.me/submissions/7ed8dec7-9edf-40ae-ac23-4f48f3097225

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_df.hex_1f.Thm_GlobalTheory_GreenBridge_unit_pow
import Theorems.hex_7f.hex_3d.Thm_GlobalTheory_GreenBridge_th_pow
import Theorems.hex_f9.hex_ff.Thm_GlobalTheory_GreenBridge_th_inj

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
theorem _root_.solution (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1) :
    GlobalTheory.Published.IsRegularChar g d (th L hd x) ↔ ∀ i j, i < d → j < d → x ^ g ^ i = x ^ g ^ j → i = j := by
  refine forall₄_congr fun i j _ _ => ?_
  rw [← th_pow L hd hx, ← th_pow L hd hx]
  exact ⟨fun h e => h (congrArg (th L hd) e), fun h e => h (th_inj L hd (unit_pow hx _) (unit_pow hx _) e)⟩
end GlobalTheory.GreenBridge
