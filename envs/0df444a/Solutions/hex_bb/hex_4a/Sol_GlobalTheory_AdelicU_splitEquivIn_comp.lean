-- Prove2me | solution 1 for GlobalTheory.AdelicU.splitEquivIn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:21:53.694609+00:00
-- url     : https://prove2.me/submissions/97c97763-bc2c-4cdf-89e6-88600d8c8022

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
  (h : IsCMExt F E σ) (hJ : IsHermND σ J)
namespace GlobalTheory.AdelicU
theorem _root_.solution (τ : E →ₐ[F] Fv F v) (β : GL (Fin n) (Fv F v)) (g : GLoc σ J v) :
    splitEquivIn h hJ (τ.comp σ) (dualConj 1 (splitGram hJ τ * β)) g = dualConj 1 (splitEquivIn h hJ τ β g) := by
  have e : ∀ x, dualConj (splitGram hJ τ) x = dualConj 1 (splitGram hJ τ * x * (splitGram hJ τ)⁻¹) := fun x =>
    Units.ext (by
      rw [dualConj_one_val, dualConj_val, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul])
  rw [splitEquivIn_apply, splitEquivIn_apply, splitHom_comp hJ, e, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  group
end GlobalTheory.AdelicU
