-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.sum_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:04.399981+00:00
-- url     : https://prove2.me/submissions/8da0cff4-b79f-437e-ae89-ecad2963147d

import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
import Definitions.hex_df.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsB
import Theorems.hex_d6.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_zero_ne_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
variable (hk : 1 ≤ k) (d : ℂ)
include hk
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
theorem _root_.solution {f : Fin (k + 1) → ℂ} (hf : ∀ l, l ≠ 0 → l ≠ Fin.last k → f l = 0) :
    ∑ l, f l = f 0 + f (Fin.last k) := Finset.sum_eq_add 0 (Fin.last k) (zero_ne_last hk) (fun c _ hc => hf c hc.1 hc.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
end ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
