-- Prove2me | solution 1 for GlobalTheory.PrinTwo.exists_ev_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:36.84728+00:00
-- url     : https://prove2.me/submissions/d9984b29-7562-4cdc-911b-5520bc9a2a23

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
import Theorems.hex_af.hex_20.Thm_GlobalTheory_PrinTwo_Spher_act_one
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_PrinTwo_Spher_leftChar_eq_one
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_ParahoricVec_act_one
import Theorems.hex_69.hex_07.Thm_GlobalTheory_ParahoricVec_exists_biequivariant
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo
open Spher
namespace GlobalTheory.PrinTwo
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram μ₁ → GlobalTheory.SplitWeil.IsUnram μ₂ → ∃ f : GlobalTheory.PrinTwo.PSp μ₁ μ₂, GlobalTheory.PrinTwo.ev f 1 ≠ 0 := by
  intro k _ _ _ _ μ₁ μ₂ h₁ h₂
  obtain ⟨f, f1, fl, fr⟩ := GlobalTheory.ParahoricVec.exists_biequivariant (parab k (two (stdSum (rfl : 1 + 1 = 1 + 1))))
    (KO k (Fin (1 + 1))) (leftChar μ₁ μ₂) 1 (fun p j h => by
      rw [MonoidHom.one_apply]
      exact leftChar_eq_one h₁ h₂ p (h ▸ j.2))
  let F : GL (Fin (1 + 1)) k → ℂ ⊗[ℂ] ℂ := fun g => f g • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
  refine ⟨⟨⟨F, fun p g => ?_⟩, ?_⟩, ?_⟩
  · show f ((p : GL (Fin (1 + 1)) k) * g) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
    simp only [F]
    rw [map_smul, act_one, fl, smul_smul, mul_comm]
  · refine mem_smoothPart_of_nhds (Filter.mem_of_superset
      (GlobalTheory.SplitFlip.isOpen_KO.mem_nhds (one_mem _)) fun u hu => ?_)
    apply Subtype.ext
    funext x
    show f (x * u) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = f x • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    have := fr x ⟨u, hu⟩
    simp only [MonoidHom.one_apply, Units.val_one, mul_one] at this
    rw [this]
  · show TensorProduct.lid ℂ ℂ (f 1 • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ≠ 0
    simp [f1]
end GlobalTheory.PrinTwo
