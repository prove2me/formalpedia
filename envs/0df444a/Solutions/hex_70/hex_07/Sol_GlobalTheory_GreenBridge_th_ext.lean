-- Prove2me | solution 1 for GlobalTheory.GreenBridge.th_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:05.686047+00:00
-- url     : https://prove2.me/submissions/f425e28f-510c-4fc6-8ff7-716c3224bad3

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots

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
theorem _root_.solution (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {θ θ' : (KK g d)ˣ →* ℂˣ}
    (h : ((θ (uu L hd) : ℂˣ) : ℂ) = θ' (uu L hd)) : θ = θ' :=
  (MonoidHom.eq_iff_eq_on_generator (mem_zpowers_uu L hd) θ θ').2 (Units.ext h)
end GlobalTheory.GreenBridge
