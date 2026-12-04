-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.finCovol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:49.191477+00:00
-- url     : https://prove2.me/submissions/e889a5c5-925d-4397-b2fe-afb9ca438064

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_PHeisFC_exU
import Theorems.hex_c5.hex_30.Thm_Formalism_IndefR_PHeisFC_meas_FD
import Theorems.hex_6a.hex_7b.Thm_Formalism_IndefR_PHeisFC_FD_sub_compact
import Theorems.hex_0f.hex_57.Thm_Formalism_IndefR_PHeisFC_countable_ratL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution {D : D7} (V W : HSp D) : Formalism.IndefR.Heis.FinCovol V W := by
  haveI := countable_ratL V W
  obtain ⟨K, hK, hFK⟩ := FD_sub_compact V W
  have hfd : ∀ μ : Measure (WA V W), IsAddFundamentalDomain (ratL V W) (FD V W) μ :=
    fun μ => IsAddFundamentalDomain.mk' (meas_FD V W).nullMeasurableSet (exU V W)
  refine ⟨⟨Measure.addHaar, FD V W, inferInstance, hfd _⟩, fun μ 𝓕 hμ h𝓕 => ?_⟩
  rw [h𝓕.measure_eq (hfd μ)]
  exact (measure_mono hFK).trans_lt hK.measure_lt_top
end Formalism.IndefR.PHeisFC
