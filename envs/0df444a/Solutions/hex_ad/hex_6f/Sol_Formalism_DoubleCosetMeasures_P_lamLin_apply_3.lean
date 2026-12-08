-- Prove2me | solution 3 for Formalism.DoubleCosetMeasures.P.lamLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:33.978522+00:00
-- url     : https://prove2.me/submissions/bb682435-c31f-450e-8827-701ff6552310

import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_82.hex_b1.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LowUniMulVecELast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open Formalism Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P
open Formalism.DoubleCosetMeasures
variable {K : Type} [CommRing K] (R : Subring K) {n : ℕ}
theorem solution (Z : Matrix (Fin n) (Fin n) K) (v : Fin n → R) :
    lamLin R Z v = Submodule.mkQ _ (lastCoord R (Z⁻¹ *ᵥ coeLin R v)) := by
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
  | (try unfold lamLin; try unfold Submodule.mkQ; try unfold lastCoord; first | rfl | simp_all | ring | omega | grind | aesop)
