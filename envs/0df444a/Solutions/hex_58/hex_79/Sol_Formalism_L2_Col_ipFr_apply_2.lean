-- Prove2me | solution 2 for Formalism.L2.Col.ipFr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:40.839484+00:00
-- url     : https://prove2.me/submissions/8f5d8c45-6ec0-4cca-9e2d-7e0631c16881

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
  rfl
