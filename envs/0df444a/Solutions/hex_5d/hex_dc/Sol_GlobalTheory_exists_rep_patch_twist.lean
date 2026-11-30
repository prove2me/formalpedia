-- Prove2me | solution 1 for GlobalTheory.exists_rep_patch_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:43.511585+00:00
-- url     : https://prove2.me/submissions/e0562c1b-fe24-48a0-85fe-e987e9074e65

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_64.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwist
import Theorems.hex_22.hex_37.Thm_GlobalTheory_exists_hom_patch_of_agree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (Γ k : Type) [Group Γ] [Field k] (n : ℕ) (ρ₀ ρ' : Γ →* GL (Fin n) k) (η₀ η : Γ →* ℤˣ) (P : GL (Fin n) k) (s : Γ), η₀ s = 1 → η s = -1 → (∀ g, η₀ g = 1 → η g = 1 → ρ' g = P⁻¹ * ρ₀ g * P) → (∀ Y : Matrix (Fin n) (Fin n) k, (∀ g, η₀ g = 1 → η g = 1 → ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ∃ ρ : Γ →* GL (Fin n) k, (∀ g, η₀ g = 1 → ρ g = ρ₀ g) ∧ ∀ g, η g = 1 → ρ g = P * ρ' g * P⁻¹ := by
  intro Γ k _ _ n ρ₀ ρ' η₀ η P s hs0 hs1 hagree hcomm
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_hom_patch_of_agree ρ₀ ((MulAut.conj P).toMonoidHom.comp ρ') η₀ η s hs0 hs1
    (fun g h0 h1 => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hagree g h0 h1]
      group)
    (fun y hy => by
      apply Units.ext
      simp only [Units.val_mul]
      apply hcomm
      intro g h0 h1
      simpa only [Units.val_mul] using congrArg Units.val (hy g h0 h1))
  refine ⟨ρ, hρ0, fun g hg => ?_⟩
  rw [hρ1 g hg]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
end GlobalTheory
