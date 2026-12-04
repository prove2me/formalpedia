-- Prove2me | solution 1 for GlobalTheory.TwistRowType.lamQB_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:01:58.331311+00:00
-- url     : https://prove2.me/submissions/ced58e1f-0dd3-45b0-a82e-bb15ffc58009

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Theorems.hex_db.hex_84.Thm_GlobalTheory_TwistRowType_unitV_mul_eq_one
import Theorems.hex_5c.hex_84.Thm_GlobalTheory_TwistRowType_redP_det_block
import Theorems.hex_bd.hex_29.Thm_GlobalTheory_TwistRowType_block_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace GlobalTheory.TwistRowType
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → ∀ (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (kj n : ℕ), ∀ g ∈ LocE.JQ P q kj n 0, LocE.lamQB ξ kj n g.toLinearMap * LocE.lamQB ξ kj n (g⁻¹).toLinearMap = 1 := by
  intro E K _ _ _ _ P q hq0 hq ξ kj n g hgJ
  rw [LocE.JQ, Subgroup.mem_inf] at hgJ
  obtain ⟨hg, hp⟩ := hgJ
  have hg' : g⁻¹ ∈ stabL E (n + 0) (stdAt E (n + 0) P) := Subgroup.inv_mem _ hg
  rw [LocE.lamQB, LocE.lamQB, ← mul_inv, unitV_mul_eq_one, inv_one]
  rw [redP_det_block P kj n hg, redP_det_block P kj n hg', ← Matrix.det_mul, ← RingHom.map_mul,
    block_mul P q hq0 hq kj n hg hg' hp, Matrix.det_one]
end GlobalTheory.TwistRowType
