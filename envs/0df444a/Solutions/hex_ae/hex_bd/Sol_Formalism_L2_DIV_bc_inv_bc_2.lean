-- Prove2me | solution 2 for Formalism.L2.DIV.bc_inv_bc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:55.164648+00:00
-- url     : https://prove2.me/submissions/14ab2fc3-9bd3-4bd7-9c74-b791dc5bf4be

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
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
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
theorem solution {ι : Type} {n : ℕ} (B : ι → GL (Fin n) K) :
    (fun τ => Formalism.UG.bc j (B τ))⁻¹ = fun τ => Formalism.UG.bc j (B⁻¹ τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
