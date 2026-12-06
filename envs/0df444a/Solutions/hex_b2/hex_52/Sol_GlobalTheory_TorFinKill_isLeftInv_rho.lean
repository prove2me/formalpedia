-- Prove2me | solution 1 for GlobalTheory.TorFinKill.isLeftInv_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:17.811271+00:00
-- url     : https://prove2.me/submissions/9eb0b48a-6924-467f-82ec-e48011d83a0b

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
import Theorems.hex_96.hex_48.Thm_GlobalTheory_TorFinKill_decomp
import Theorems.hex_80.hex_38.Thm_GlobalTheory_TorFinKill_isLeftInv_rho_skew
import Theorems.hex_58.hex_4e.Thm_GlobalTheory_TorFinKill_rho_apply_add_I
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]
namespace GlobalTheory.TorFinKill
theorem _root_.solution {J : Matrix (Fin n) (Fin n) ℂ} (hJh : Jᴴ = J) (hJ : IsUnit J.det)
    {s : Matrix (Fin n) (Fin n) ℂ → G} (hs : IsMulOn J s)
    {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)} (hρ : IsRightDer J s ρ) {N : Subgroup G}
    (Y : Matrix (Fin n) (Fin n) ℂ) {f : smLoc J s} (hf : IsLeftInv N f) : IsLeftInv N (ρ Y f) := by
  obtain ⟨h1, h2, hY⟩ := decomp hJh hJ Y
  have e1 := isLeftInv_rho_skew hs hρ h1 hf
  have e2 := isLeftInv_rho_skew hs hρ h2 hf
  intro ν hν g
  rw [rho_apply_add_I ρ _ _ hY, rho_apply_add_I ρ _ _ hY, e1 ν hν, e2 ν hν]
end GlobalTheory.TorFinKill
