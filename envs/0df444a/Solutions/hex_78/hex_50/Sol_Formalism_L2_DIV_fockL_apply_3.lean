-- Prove2me | solution 3 for Formalism.L2.DIV.fockL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:16.446772+00:00
-- url     : https://prove2.me/submissions/7a89f7da-7c26-4a42-9f72-3b459165eaf4

import Mathlib
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [StarRing K] {σ : Type}
theorem solution (f g : MvPolynomial σ K) : fockL f g = fockS f g := by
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
  | (try unfold fockL; try unfold fockS; first | rfl | simp_all | ring | omega | grind | aesop)
