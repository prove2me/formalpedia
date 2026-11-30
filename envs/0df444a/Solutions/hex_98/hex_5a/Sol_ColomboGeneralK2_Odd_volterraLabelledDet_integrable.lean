-- Prove2me | solution 1 for ColomboGeneralK2.Odd.volterraLabelledDet_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:52.696326+00:00
-- url     : https://prove2.me/submissions/e1da9ac8-303d-4956-9ce4-ecd29d8cb79b

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_db.hex_5e.Thm_ColomboGeneralK2_Odd_det_columns_integrable
import Theorems.hex_91.hex_3b.Thm_ColomboGeneralK2_Odd_volterraColumnKernel_integrable

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    Integrable
      (fun z : (Fin m ⊕ Fin m) → Real ↦
        Matrix.det (fun i j ↦ volterraColumnKernel q x s u i j (z j)))
      (Measure.pi fun _ : Fin m ⊕ Fin m ↦ (volume : Measure Real)) :=
  det_columns_integrable _ (volterraColumnKernel_integrable q x s u)
end ColomboGeneralK2.Odd
