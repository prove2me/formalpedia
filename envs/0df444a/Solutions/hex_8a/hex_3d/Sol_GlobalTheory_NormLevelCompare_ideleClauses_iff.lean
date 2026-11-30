-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.ideleClauses_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:23.604817+00:00
-- url     : https://prove2.me/submissions/046d26a4-b1c2-4414-a8f3-454bbd9f2c07

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_2b.hex_17.Thm_GlobalTheory_NormLevelCompare_isUnitIdele_iff
import Theorems.hex_39.hex_15.Thm_GlobalTheory_NormLevelCompare_normScale_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {K : Type} [Field K] [NumberField K]
include he
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.IdeleNormScaleAt K ↔ ∀ s : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Idele K,
      (∃! q : ℚ, 0 < q ∧ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond s q) ∧
      ∀ q : ℚ, 0 < q → IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond s q →
        (∃ x : Kˣ, Algebra.norm ℚ (x : K) = q⁻¹) ∧ (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsUnitIdele s → q = 1) := by
  rw [(uK e K).surjective.forall]
  refine forall_congr' fun s => and_congr ?_ ?_
  · constructor
    · rintro ⟨q, hq, hu⟩
      refine ⟨q, (normScale_iff e he s q).2 hq, fun r hr => ?_⟩
      exact congrArg Units.val (hu (Units.mk0 r hr.1.ne') ((normScale_iff e he s _).1 hr))
    · rintro ⟨q, hq, hu⟩
      refine ⟨Units.mk0 q hq.1.ne', (normScale_iff e he s _).1 hq, fun r hr => ?_⟩
      exact Units.ext (hu r ((normScale_iff e he s r).2 hr))
  · rw [isUnitIdele_iff e he]
    constructor
    · intro H q hq hc
      obtain ⟨h1, h2⟩ := H (Units.mk0 q hq.ne') ((normScale_iff e he s _).1 ⟨hq, hc⟩)
      exact ⟨by simpa using h1, fun hs => congrArg Units.val (h2 hs)⟩
    · intro H q hq
      obtain ⟨h0, hc⟩ := (normScale_iff e he s q).2 hq
      obtain ⟨h1, h2⟩ := H q h0 hc
      exact ⟨by simpa using h1, fun hs => Units.ext (h2 hs)⟩
end GlobalTheory.NormLevelCompare
