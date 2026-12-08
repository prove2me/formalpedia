-- Prove2me | solution 3 for GlobalTheory.OrbitUnfold.ConjSelf.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:10.24362+00:00
-- url     : https://prove2.me/submissions/167583a9-6e2e-4ed9-96ad-ac3d01c058c8

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]
theorem solution (η : Γ) (γ : ConjSelf Γ) : val (η • γ) = η * val γ * η⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
