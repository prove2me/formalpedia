-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.semiFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:01:26.397585+00:00
-- url     : https://prove2.me/submissions/60221c57-fc65-492d-bf3a-32f270954b4a

import Definitions.hex_66.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_ZeroRight
import Definitions.hex_d5.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SupPerp
import Theorems.hex_00.hex_63.Thm_PositivityTheory_Rg_Sw_LC_CoreA_PosH_sup_perp
import Theorems.hex_a1.hex_d3.Thm_PositivityTheory_Rg_Sw_LC_CoreA_PosH_add_left
import Theorems.hex_11.hex_82.Thm_PositivityTheory_Rg_Sw_LC_CoreA_PosH_definite
import Theorems.hex_18.hex_7e.Thm_PositivityTheory_Rg_Sw_LC_CoreA_PosH_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open CoreA
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution : SemiFam := by
  intro V _ _ _ φ hadd hsmul hherm hpos ι T hT
  have h : PosH φ := ⟨hadd, hsmul, hherm, hpos⟩
  refine ⟨fun v => ?_, fun v hv hvW => ?_⟩
  · have hv : v ∈ (⨆ i, LinearMap.range (T i)) ⊔ h.perp (⨆ i, LinearMap.range (T i)) := by
      rw [h.sup_perp]; trivial
    obtain ⟨w, hw, v₀, hv₀, hvw⟩ := Submodule.mem_sup.1 hv
    refine ⟨v₀, w, by rw [← hvw, add_comm], fun i => ?_, hw⟩
    obtain ⟨j, hj⟩ := hT i
    apply h.definite
    have hmem : T j (T i v₀) ∈ ⨆ i, LinearMap.range (T i) :=
      Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)
    rw [hj, hherm (T j (T i v₀)) v₀, hv₀ _ hmem, star_zero]
  · apply h.definite
    refine Submodule.iSup_induction (motive := fun w => φ w v = 0) _ hvW ?_ (h.zero_left v) ?_
    · intro j w hw
      obtain ⟨u, rfl⟩ := hw
      obtain ⟨j', hj'⟩ := hT j
      rw [hj', hv j', h.zero_right]
    · intro x y hx hy
      rw [h.add_left, hx, hy, add_zero]
end PositivityTheory.Rg.Sw.LC
