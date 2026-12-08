-- Prove2me | solution 3 for UpperTheory.V.Alg.coeff_wcomp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:28.172526+00:00
-- url     : https://prove2.me/submissions/16087141-3988-4a43-b23a-32a15675c9d4

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries
open UpperTheory UpperTheory.V UpperTheory.V.Alg
attribute [instance] IsCO.complete IsCO.isLocalHom
variable (O : Type) [CommRing O] {σ X : Type} [AddCommGroup X] (wt : σ → X)
open Classical
theorem solution (j : X) (f : MvPowerSeries σ O) (n : σ →₀ ℕ) :
    coeff n (wcomp O wt j f) = if Finsupp.weight wt n = j then coeff n f else 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold wcomp; try unfold Finsupp.weight; first | rfl | omega | ring | norm_num | simp_all | grind)
