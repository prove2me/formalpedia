-- Prove2me | solution 4 for PI.UnimodularOrthogonalQuadratic.Loc.cong_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:57.36994+00:00
-- url     : https://prove2.me/submissions/ed9f5e74-1945-46fb-b9e3-7321f600f0de

import Mathlib
import Definitions.hex_96.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularOrthogonal_MatOrthoLocal
import Definitions.hex_a1.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularOrthogonal_LocalOrthogonalMatrixOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnimodularOrthogonalQuadratic PI.UnimodularOrthogonalQuadratic.Loc
open Matrix
variable {S : Type} [CommRing S] [StarRing S]
theorem solution {n : ℕ} (P H : Matrix (Fin n) (Fin n) S) (a : Fin n) :
    (P * H * Pᴴ) a a = q H (P a) := by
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
