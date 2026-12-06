-- Prove2me | solution 1 for GlobalTheory.PMon.RatioTransport.isUnit_lpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:23:22.578885+00:00
-- url     : https://prove2.me/submissions/51a4d56c-bcf0-41a8-9da8-34f5c2020f93

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioProportionalTarget
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmSubOneNeZeroPt
import Definitions.hex_23.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioIntegral
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.RatioTransport
open GlobalTheory.PMon.Gauss
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
namespace GlobalTheory.PMon.RatioTransport
theorem _root_.solution (m : ℕ) : IsUnit ((l : P.R.B) ^ m) := by
  have h : IsUnit (l : ℚ_[l]) := (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : (l : ℚ_[l]) ≠ 0).isUnit
  have h2 := h.map (algebraMap ℚ_[l] P.R.B)
  rw [map_natCast] at h2
  exact h2.pow m
end GlobalTheory.PMon.RatioTransport
