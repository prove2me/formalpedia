-- Prove2me | solution 2 for Formalism.L2.DIV.pb_fockS_triv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:00.744954+00:00
-- url     : https://prove2.me/submissions/a418004e-28fa-4ee2-9ce4-2b5ac02e733a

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
theorem solution {σ : Type} (f g : MvPolynomial σ K) :
    @fockS K _ starRingOfComm σ f g = fockB f g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
