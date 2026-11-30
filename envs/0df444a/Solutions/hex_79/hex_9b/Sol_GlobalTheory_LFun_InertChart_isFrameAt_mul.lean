-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.isFrameAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:35.199754+00:00
-- url     : https://prove2.me/submissions/e4e3ecca-9f1e-49ab-8fc4-232be0460522

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_a9.hex_43.Thm_Formalism_UG_Final_StabStd
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution {a k : GL (Fin n) (w.adicCompletion E)} (ha : IsFrameAt w L a) (hk : k ∈ KGL w n) :
    IsFrameAt w L (a * k) ∧ ∀ g : GL (Fin n) (w.adicCompletion E),
      (∀ z, z ∈ latAt w L ↔ g.1 *ᵥ z ∈ latAt w L) ↔ a⁻¹ * g * a ∈ KGL w n := by
  have e := Final.StabStd (w.adicCompletion E) (Ov E w) (Fin n) Subtype.val_injective
  have hm : ∀ y : Fin n → w.adicCompletion E, y ∈ stdLat (n := Fin n) (Ov E w) ↔ ∀ i, y i ∈ Ov E w := fun y =>
    ⟨fun h i => by obtain ⟨r, hr⟩ := h i trivial; exact hr ▸ r.2, fun h i _ => ⟨⟨_, h i⟩, rfl⟩⟩
  refine ⟨fun y => ?_, fun g => ⟨fun hg => e.le fun y => ?_, fun hg z => ?_⟩⟩
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← ha, ← hm, ← hm]
    exact e.ge hk y
  · rw [hm, hm, ha, ha, hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
      ← mul_assoc, mul_inv_cancel_left]
  · have := e.ge hg ((a⁻¹).1 *ᵥ z)
    rwa [hm, hm, ha, ha, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
      ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, ← mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel_right] at this
end GlobalTheory.LFun.InertChart
