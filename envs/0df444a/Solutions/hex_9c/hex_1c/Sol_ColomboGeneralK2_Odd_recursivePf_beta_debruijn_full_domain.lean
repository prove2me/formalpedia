-- Prove2me | solution 1 for ColomboGeneralK2.Odd.recursivePf_beta_debruijn_full_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:41.500136+00:00
-- url     : https://prove2.me/submissions/ab64f83c-5301-4e0f-94ca-0438d79b8112

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Theorems.hex_93.hex_05.Thm_ColomboGeneralK2_Odd_recursivePf_debruijn_full_domain

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat}
    [SigmaFinite mu]
    (Z : X → Fin (2 * m) → Fin 2 → Real) :
    FullDomainDeBruijnTarget mu m Z := by
  intro hZ
  exact recursivePf_debruijn_full_domain mu Z hZ
end ColomboGeneralK2.Odd
