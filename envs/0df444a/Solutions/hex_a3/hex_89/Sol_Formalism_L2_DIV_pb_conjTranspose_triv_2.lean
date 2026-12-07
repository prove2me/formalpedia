-- Prove2me | solution 2 for Formalism.L2.DIV.pb_conjTranspose_triv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:08.270465+00:00
-- url     : https://prove2.me/submissions/b5b5d479-449a-4c1d-bb01-8f029fa7f26e

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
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
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution (A : Matrix (Fin n) (Fin n) K) :
    @Matrix.conjTranspose _ _ K starRingOfComm.toStarAddMonoid.toInvolutiveStar.toStar A = Aᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
