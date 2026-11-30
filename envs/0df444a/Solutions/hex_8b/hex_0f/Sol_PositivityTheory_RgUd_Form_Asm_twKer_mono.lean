-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Asm.twKer_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:38.044391+00:00
-- url     : https://prove2.me/submissions/d9c5e16c-d613-4aad-964a-b812286c3b5a

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.Asm
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    {H K : Subgroup G} (hHK : H ≤ K) (χH : H →* ℂˣ) (χK : K →* ℂˣ)
    (hχ : ∀ h : H, χH h = χK (Subgroup.inclusion hHK h)) : twKer ρ H χH ≤ twKer ρ K χK := by
  refine Submodule.span_le.2 ?_
  rintro w ⟨n, v, rfl⟩
  exact Submodule.subset_span ⟨Subgroup.inclusion hHK n, v, by rw [hχ]; rfl⟩
end PositivityTheory.RgUd.Form.Asm
