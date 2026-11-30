-- Prove2me | solution 1 for PositivityTheory.RgHe3.k_irreducible_existence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:56.351128+00:00
-- url     : https://prove2.me/submissions/9fd6d6a7-163e-4f2a-9a8c-6b08168c738f

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
import Theorems.hex_ff.hex_c4.Thm_PositivityTheory_RgHe3_KIrreducibleExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : KIrrEx := by
  intro n ε M _ _ E _ hU N hN L y hyN hy0 hyK hy
  obtain ⟨F, hF, hFk, hyF⟩ := hyK
  have hF' : FiniteDimensional ℂ (F ⊓ N : Submodule ℂ M) := Submodule.finiteDimensional_of_le inf_le_left
  have hFk' : IsKStableSub ε E (F ⊓ N) := fun a b h v hv => ⟨hFk a b h v hv.1, hN a b v hv.2⟩
  obtain ⟨V, hV, hVi⟩ := KIrreducibleExistence.main hU (F ⊓ N) hF' hFk' L y ⟨hyF, hyN⟩ hy0 hy
  exact ⟨V, hV.trans inf_le_right, hVi⟩
end PositivityTheory.RgHe3
