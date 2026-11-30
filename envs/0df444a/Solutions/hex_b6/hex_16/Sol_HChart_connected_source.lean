-- Prove2me | solution 1 for HChart.connected_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:14.6148+00:00
-- url     : https://prove2.me/submissions/f6dd32ee-bef2-473c-bdbb-4d47570cf375

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
import Theorems.hex_c0.hex_a6.Thm_chart_target_nonempty
import Theorems.hex_4f.hex_6b.Thm_partial_homeo_source_connected_iff_target_connected


set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
namespace HChart
theorem _root_.solution (a : HChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by
  apply (partial_homeo_source_connected_iff_target_connected a.toOpenPartialHomeomorph).mpr
  obtain ⟨x, hx⟩ := a.target_iio
  have hne : a.target.Nonempty := chart_target_nonempty _ h
  rw [←hx] at hne ⊢
  exact ⟨hne, isPreconnected_Iio⟩
end HChart
