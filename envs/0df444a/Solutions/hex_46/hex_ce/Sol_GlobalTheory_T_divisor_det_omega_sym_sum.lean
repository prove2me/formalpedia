-- Prove2me | solution 1 for GlobalTheory.T.divisor_det_omega_sym_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:35.781946+00:00
-- url     : https://prove2.me/submissions/4f93206d-db8c-4a8a-8b2f-1c5b1fbd3e7a

import Mathlib
import Definitions.hex_21.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSum
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_81.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSumStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d9.hex_11.Thm_GlobalTheory_DetOm_div_adl_detOmegaSym
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (c : O.s.Comp), (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).D = ∑ k : Fin (D.R.f * O.N), (-1 : ℤ) • (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).D := by
  first | exact @GlobalTheory.DetOm.div_adl_detOmegaSym | exact GlobalTheory.DetOm.div_adl_detOmegaSym | (intros; apply GlobalTheory.DetOm.div_adl_detOmegaSym <;> assumption)
end _root_.GlobalTheory.T
