-- Prove2me | solution 1 for GlobalTheory.Amp.SecBound.eucl_le_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:42:27.110136+00:00
-- url     : https://prove2.me/submissions/c1d31814-571d-4356-8957-96f38963ed9b

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
import Theorems.hex_57.hex_e6.Thm_GlobalTheory_Amp_SecBound_eucl_eq_norm
import Theorems.hex_19.hex_53.Thm_GlobalTheory_Amp_SecBound_eucl_Hb
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_Amp_SecBound_herm_Hb_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SecBound
variable {k r : ℕ}
namespace GlobalTheory.Amp.SecBound
theorem _root_.solution (v : Fin (k + 1) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w, eucl w ≤ 1 → ‖herm (Hb k) v w‖ ≤ M) : eucl v ≤ M := by
  have h0 : 0 ≤ eucl v := Real.sqrt_nonneg _
  rcases h0.eq_or_lt with e | hpos
  · rw [← e]; exact hM
  have h1 := h ((((eucl v)⁻¹ : ℝ) : ℂ) • (Hb k *ᵥ v)) (by
    rw [eucl_eq_norm, WithLp.toLp_smul, norm_smul, ← eucl_eq_norm, eucl_Hb, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 h0), inv_mul_cancel₀ hpos.ne'])
  have h2 : herm (Hb k) v ((((eucl v)⁻¹ : ℝ) : ℂ) • (Hb k *ᵥ v)) = ((eucl v : ℝ) : ℂ) := by
    have := herm_Hb_self v
    unfold herm at this ⊢
    rw [star_smul, smul_dotProduct, this, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rwa [h2, Complex.norm_real, Real.norm_of_nonneg h0] at h1
end GlobalTheory.Amp.SecBound
