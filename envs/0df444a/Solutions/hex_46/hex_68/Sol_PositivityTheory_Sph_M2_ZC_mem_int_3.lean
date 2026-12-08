-- Prove2me | solution 3 for PositivityTheory.Sph.M2.ZC.mem_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:01.652408+00:00
-- url     : https://prove2.me/submissions/9885ff2f-0da2-467a-9be5-ce97d539a2ee

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_UnitarySwap_mem_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {y : L} : y ∈ intL L ↔ Valued.v y ≤ (1 : WithZero (Multiplicative ℤ)) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold WithZero; try unfold Multiplicative; first | tauto | simp_all | grind | aesop)
