-- Prove2me | solution 3 for GlobalTheory.VolBridge.locHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:36:24.086486+00:00
-- url     : https://prove2.me/submissions/9728360e-6cb6-4777-bace-f6ec7e5121ee

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.VolBridge
variable {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} (e : A ≃ Fin N)
theorem solution (x : Sp E N ≃ₗ[E] Sp E N) : (locHom ι e x).val = toLoc ι e e x.toLinearMap := by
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
  | (try unfold locHom; try unfold val; try unfold toLoc; first | rfl | simp_all | ring | omega | grind | aesop)
