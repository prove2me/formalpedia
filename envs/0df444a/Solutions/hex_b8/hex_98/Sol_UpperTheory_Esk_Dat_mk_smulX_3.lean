-- Prove2me | solution 3 for UpperTheory.Esk.Dat.mk_smulX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:50.670772+00:00
-- url     : https://prove2.me/submissions/729111ed-ed1c-4807-90a9-e2a601bcb869

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.Dat
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
theorem solution (γ : GL (Fin 2) F) (z : D.Xs) : (γ : PG F) • z = D.act γ z := by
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
  | (try unfold D.act; first | rfl | omega | ring | norm_num | simp_all | grind)
