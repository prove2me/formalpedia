-- Prove2me | solution 2 for GlobalTheory.ThK.LemF.QuotInv.StabCoord.continuous_mat_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:50:26.168487+00:00
-- url     : https://prove2.me/submissions/d6c498e5-a7af-4e4d-bc8a-1f4092b95403

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable {R : Type} [Zero R] {ev : AF F → R}
theorem solution (X : Spc F E n) (ev : AF F → R) (x y : Fin n → E) :
    Continuous fun l : stabAtPair σ X ev x y => mat l.1.1.1 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold stabAtPair; try unfold mat; first | fun_prop | continuity | measurability | simp_all | aesop)
