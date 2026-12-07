-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mat_inv_mul_1a8dcd2a36fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:16.121126+00:00
-- url     : https://prove2.me/submissions/be6c52f9-80e8-4f7b-9d67-a17c0cbcbce3

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_3f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedAutomorphicInvariance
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.LeviU
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.LeviU
theorem _root_.solution (g : GAd σ J) : (matHom _ σ J g⁻¹).1 * (matHom _ σ J g).1 = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.LeviU
