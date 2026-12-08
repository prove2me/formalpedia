-- Prove2me | solution 3 for Formalism.L2.Col.ipFr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:00.19767+00:00
-- url     : https://prove2.me/submissions/1c248848-0fb0-43ff-967b-8bbb8f96c8ab

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n) (o : Frames G) (f g : Frames G → ℂ) :
    ipFr G lam o f g = nfAll lam (polOf G (shiftOf lam) o g) (polOf G (shiftOf lam) o f) := by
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
  | (try unfold ipFr; try unfold lam; try unfold nfAll; first | rfl | simp_all | ring | omega | grind | aesop)
