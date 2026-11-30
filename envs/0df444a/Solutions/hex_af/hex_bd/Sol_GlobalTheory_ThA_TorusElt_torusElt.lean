-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.torusElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:05.37605+00:00
-- url     : https://prove2.me/submissions/5c3e03b2-ba17-4275-8071-4cf5d4fb77eb

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_ThA_TorusElt_aT_mem
import Theorems.hex_78.hex_75.Thm_GlobalTheory_ThA_TorusElt_aT_comm
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_ThA_TorusElt_conj_mem
import Theorems.hex_5f.hex_ee.Thm_P2M_GlobalTheory_ThA_TorusElt_conj_mem__652e791bd9f5
import Theorems.hex_c4.hex_4c.Thm_GlobalTheory_ThA_TorusElt_ell_conj
import Theorems.hex_26.hex_7f.Thm_GlobalTheory_ThA_TorusElt_zhat_conj
import Theorems.hex_a2.hex_db.Thm_GlobalTheory_ThA_TorusElt_bigCell_conj
import Theorems.hex_46.hex_38.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_ell_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution : ∀ (k r : ℕ) (α : ℂ), α ≠ 0 → aT k r α ∈ B.GV k r ∧ (∀ z, inWb k r z → (∀ h ∈ UWset k r z, aT k r α * h = h * aT k r α) ∧ ∀ n ∈ Nset k r, aT k r α * n * (aT k r α)⁻¹ ∈ Nset k r ∧ (aT k r α)⁻¹ * n * aT k r α ∈ Nset k r ∧ ell k r z (aT k r α * n * (aT k r α)⁻¹) = α * ell k r z n) ∧ (∀ z z', inWb k r z → inWb k r z' → ∀ (g : B.Mat k r) (a b : Fin (r + 1)), Zhat k r z z' ((aT k r α)⁻¹ * g * aT k r α) a b = (star α) ^ (r - a.val) * α ^ (r - b.val) * Zhat k r z z' g a b) ∧ ∀ (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), (aT k r α)⁻¹ * bigCell k r c μ * aT k r α = bigCell k r (fun a => ((‖α‖ ^ (2 * (r - a.val)) : ℝ) : ℂ) * c a) μ := by
  intro k r α hα
  exact ⟨aT_mem hα, fun z hz => ⟨fun h hh => aT_comm hh, fun n hn =>
    ⟨conj_mem hα hn, conj_mem' hα hn, ell_conj hα hz n⟩⟩,
    fun z z' hz hz' g a b => zhat_conj hα hz hz' g a b, fun c μ => bigCell_conj hα c μ⟩
end GlobalTheory.ThA.TorusElt
