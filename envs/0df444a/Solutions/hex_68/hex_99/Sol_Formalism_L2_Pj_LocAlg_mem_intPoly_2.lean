-- Prove2me | solution 2 for Formalism.L2.Pj.LocAlg.mem_intPoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:15.472664+00:00
-- url     : https://prove2.me/submissions/63d32dd7-ba37-457f-80ab-86c006f9a697

import Definitions.hex_fe.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalIntegralPolynomials_LocStructSt
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_43.hex_8e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalIntegralPolynomials_ExistsValuationAdaptedIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.LocAlg
open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial
variable {Ω : Type} [Field Ω] {D N : ℕ}
variable {jc j0 : Fin (N + 1)} {x : Fin N → Ω}
theorem solution {σ : Type} {W : Subring Ω} {P : MvPolynomial σ Ω} :
    P ∈ intPoly σ W ↔ ∀ e, P.coeff e ∈ W := by 
  exact Iff.rfl
