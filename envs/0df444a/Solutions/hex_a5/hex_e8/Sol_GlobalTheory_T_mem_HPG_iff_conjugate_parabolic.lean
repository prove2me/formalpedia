-- Prove2me | solution 1 for GlobalTheory.T.mem_HPG_iff_conjugate_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:21.711831+00:00
-- url     : https://prove2.me/submissions/a958ed79-9d96-4583-8b6e-6dfca3247bda

import Mathlib
import Definitions.hex_ec.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolic
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_bf.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolicStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_97.hex_d8.Thm_GlobalTheory_CompanionTheory_BZRes_mem_HPG_iff_conj_mem_parab
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ} (h : (i + 1) + t = i + t + 1) (p : Mir k (i + t)), p ∈ HPG k i t ↔ wGL k h * (p : GL (Fin (i + t + 1)) k) * (wGL k h)⁻¹ ∈ parab k (two (stdSum h)) := by
  first | exact @GlobalTheory.CompanionTheory.BZRes.mem_HPG_iff_conj_mem_parab | exact GlobalTheory.CompanionTheory.BZRes.mem_HPG_iff_conj_mem_parab | (intros; apply GlobalTheory.CompanionTheory.BZRes.mem_HPG_iff_conj_mem_parab <;> assumption)
end _root_.GlobalTheory.T
