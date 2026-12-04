-- Prove2me | solution 1 for GlobalTheory.T.numDatum_numbers_eq_host_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:16.530788+00:00
-- url     : https://prove2.me/submissions/7f67c7e3-f950-4831-a062-479f36c2075c

import Mathlib
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumDatumNumbersEqHostOfCompatible
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_c4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumDatumNumbersEqHostOfCompatibleStatement
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_76.hex_c0.Thm_GlobalTheory_ColNorms_numbers_of_hostTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X), HostTie N s Pr → N.rd = D.host.rdE ∧ N.v = D.host.v ∧ N.logDerivativeAtOne = TaylorLogMetric.logDerivativeAtOne D ∧ N.logOm = TaylorLogMetric.logOmVal D ∧ TaylorLogMetric.fF D = N.R.f ∧ X.f = N.R.f ∧ Module.finrank ℚ X.E = 2 * N.R.f ∧ |(discr X.E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ X.E : ℝ)) = N.rd ∧ TaylorLogMetric.IsCurveIdeal D D.host.ccK := by
  first | exact @GlobalTheory.ColNorms.numbers_of_hostTie | exact GlobalTheory.ColNorms.numbers_of_hostTie | (intros; apply GlobalTheory.ColNorms.numbers_of_hostTie <;> assumption)
end _root_.GlobalTheory.T
