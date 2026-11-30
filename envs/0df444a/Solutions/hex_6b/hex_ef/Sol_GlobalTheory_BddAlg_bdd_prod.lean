-- Prove2me | solution 1 for GlobalTheory.BddAlg.bdd_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:52:07.041123+00:00
-- url     : https://prove2.me/submissions/036ab8cb-b855-410e-acec-4467a529cd92

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Theorems.hex_34.hex_35.Thm_GlobalTheory_BddAlg_bdd_mul
import Theorems.hex_2c.hex_84.Thm_GlobalTheory_BddAlg_bdd_of_intg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
theorem _root_.solution {ι : Type} (t : Finset ι) (f : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ t, Bdd (f i)) : Bdd (∏ i ∈ t, f i) :=
  Finset.prod_induction f Bdd (fun _ _ => bdd_mul) (bdd_of_intg intg_one) h
end GlobalTheory.BddAlg
