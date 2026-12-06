-- Prove2me | solution 2 for GlobalTheory.TorFin.NilAdj.nilRad_adj_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:55.63556+00:00
-- url     : https://prove2.me/submissions/4efb1bea-0262-4f33-8abb-0d267ff873fd

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
import Theorems.hex_29.hex_ab.Thm_GlobalTheory_TorFin_NilAdj_cube_eq_zero
import Theorems.hex_d8.hex_96.Thm_GlobalTheory_TorFin_NilAdj_sq_mem
import Theorems.hex_cd.hex_c8.Thm_GlobalTheory_TorFin_NilAdj_adj_mem
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_TorFin_NilAdj_exp_sub_one_eq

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
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj
namespace GlobalTheory.TorFin.NilAdj
theorem _root_.solution : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ), Jᴴ = J → IsUnit J.det → ∀ (x : Fin n → ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ), Y ∈ nilRad J x → J⁻¹ * Yᴴ * J ∈ nilRad J x ∧ NormedSpace.exp Y - 1 ∈ nilRad J x := by
  intro n J hJ hdet x Y hY
  refine ⟨adj_mem hJ hdet hY, ?_⟩
  rw [exp_sub_one_eq (cube_eq_zero hY)]
  exact (nilRad J x).add_mem hY ((nilRad J x).smul_mem _ (sq_mem hY))
end GlobalTheory.TorFin.NilAdj
