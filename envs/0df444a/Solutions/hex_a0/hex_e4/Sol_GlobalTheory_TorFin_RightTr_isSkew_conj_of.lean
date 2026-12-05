-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.isSkew_conj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:56:37.171315+00:00
-- url     : https://prove2.me/submissions/5c62bd8c-1dd2-43e5-ab08-e448f8da794d

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie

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
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
namespace GlobalTheory.TorFin.RightTr
theorem _root_.solution {u Z W : Matrix (Fin n) (Fin n) ℂ} (hu : IsUni J u) (h : W * u = u * Z) :
    uᴴ * (Wᴴ * J + J * W) * u = Zᴴ * J + J * Z := by
  have h' : uᴴ * Wᴴ = Zᴴ * uᴴ := by rw [← conjTranspose_mul, h, conjTranspose_mul]
  unfold IsUni at hu
  calc uᴴ * (Wᴴ * J + J * W) * u = (uᴴ * Wᴴ) * J * u + uᴴ * J * (W * u) := by noncomm_ring
    _ = Zᴴ * (uᴴ * J * u) + (uᴴ * J * u) * Z := by rw [h, h']; noncomm_ring
    _ = _ := by rw [hu]
end GlobalTheory.TorFin.RightTr
