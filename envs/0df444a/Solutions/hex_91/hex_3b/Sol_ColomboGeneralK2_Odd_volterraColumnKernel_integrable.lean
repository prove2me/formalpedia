-- Prove2me | solution 1 for ColomboGeneralK2.Odd.volterraColumnKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:13.445138+00:00
-- url     : https://prove2.me/submissions/499147cb-e445-412f-9d1e-1c39371b4061

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_6c.hex_bf.Thm_ColomboGeneralK2_Odd_leftVolterraKernel_integrable
import Theorems.hex_a7.hex_cb.Thm_ColomboGeneralK2_Odd_rightVolterraKernel_integrable

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    ∀ row col, Integrable (volterraColumnKernel q x s u row col) := by
  intro row col
  cases col with
  | inl j => exact leftVolterraKernel_integrable q _ _
  | inr j => exact rightVolterraKernel_integrable q _ _
end ColomboGeneralK2.Odd
