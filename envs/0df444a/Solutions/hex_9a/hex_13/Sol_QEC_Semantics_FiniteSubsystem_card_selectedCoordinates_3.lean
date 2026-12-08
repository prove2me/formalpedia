-- Prove2me | solution 3 for QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:55.981938+00:00
-- url     : https://prove2.me/submissions/c2ba0232-5eb1-41a9-8da6-3d11df1887dd

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
open QEC.Semantics.FiniteSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι) :
    Fintype.card S.SelectedCoordinates = S.selected.card := by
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
  | (try unfold Fintype.card; try unfold S.SelectedCoordinates; try unfold S.selected.card; first | rfl | omega | ring | norm_num | simp_all | grind)
