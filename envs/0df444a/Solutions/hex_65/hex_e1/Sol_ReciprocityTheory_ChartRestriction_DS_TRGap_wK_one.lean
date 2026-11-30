-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.wK_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:46:44.521511+00:00
-- url     : https://prove2.me/submissions/e316438e-6130-4626-ae54-9b4513ae87d9

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Theorems.hex_e5.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sigD_one
import Theorems.hex_ed.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_one
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Kset ε) :
    wK hD h1 = LinearMap.id := by
  rw [wK, sigD_one hσ hD h1, ff_one]
  exact TensorProduct.map_id
end ReciprocityTheory.ChartRestriction.DS.TRGap
