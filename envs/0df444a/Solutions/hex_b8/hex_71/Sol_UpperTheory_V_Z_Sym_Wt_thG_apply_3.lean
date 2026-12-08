-- Prove2me | solution 3 for UpperTheory.V.Z.Sym.Wt.thG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:53.743316+00:00
-- url     : https://prove2.me/submissions/136f6c28-e48c-49ad-8646-30157d7c394b

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {I : Type} {d : ℕ}
variable [Fintype I]
theorem solution (j : ℕ) (P : VG I j) (S : I → Bool) : thG I j P S = sg S • swp 3 (dg j S) (P S) := by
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
  | (try unfold thG; try unfold swp; first | rfl | simp_all | ring | omega | grind | aesop)
